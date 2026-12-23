import ConLecheX86.F2.Prove.Head.RegStated

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

structure Way (wm : WMem (KView.withEnv W)) (y : KArgs (KView.withEnv W) RunA) (t : MachineData) (b : BitVec 64) (g g' : G W) (q : MachineData) : Prop where
  rbp : q.regs.rbp.toBitVec = b
  rsp : q.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64
  df : q.df = false
  r14 : q.regs.r14 = t.regs.r14
  r15 : q.regs.r15 = t.regs.r15
  rep : KRep (KView.withEnv W) y.fe g'.x g'.σ
  geom : KGeom (KView.withEnv W) g.x g'.x
  ext : g.σ.store.Ext g'.σ.store
  fuel : g'.φ ≤ g.φ
  pads : KPadsKept g.σ.store g'.σ.store g.x.img g'.x.img
  note : NoteOK wm g'.s.sb g'.w.nt g'.s.A g'.σ.store g'.x.kept

theorem Facts.way {l : Lab} {g : G W} {q : MachineData} (h : Facts L hs K C wm n y t b M l g q)
    (hn : NoteOK wm g.s.sb g.w.nt g.s.A g.σ.store g.x.kept) : Way wm y t b g g q :=
  ⟨h.rbp, h.rsp, h.df, h.r14, h.r15, h.rep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, KPadsKept.refl _ _, hn⟩

theorem NoteOK.at {l : Lab} {s : MS} {w : HW} {st : Store} {k : (KView.withEnv W).Kept} (h : NoteOK wm s.sb w.nt s.A st k) : NoteAt wm l s w st k := by
  cases l <;> first | exact h | exact h.mono (Nat.zero_le _) | trivial

/-- Another machine state with the same five registers, and another state of the machine, header. -/
theorem Way.upd {g g' : G W} {q q' : MachineData} (h : Way wm y t b g g' q) (s' : MS) (w' : HW) (h1 : q'.regs.rbp = q.regs.rbp) (h2 : q'.regs.rsp = q.regs.rsp)
    (h3 : q'.df = q.df) (h4 : q'.regs.r14 = q.regs.r14) (h5 : q'.regs.r15 = q.regs.r15)
    (hn : NoteOK wm s'.sb w'.nt s'.A g'.σ.store g'.x.kept) : Way wm y t b g { g' with s := s', w := w' } q' :=
  ⟨by rw [h1]; exact h.rbp, by rw [h2]; exact h.rsp, by rw [h3]; exact h.df, by rw [h4]; exact h.r14, by rw [h5]; exact h.r15, h.rep, h.geom, h.ext, h.fuel, h.pads, hn⟩

/-- **The way ends at a label.** -/
theorem Way.did {l l' : Lab} {g g' : G W} {q : MachineData} (h : Way wm y t b g g' q) (h1 : l ≠ .round) (h2 : l ≠ .old)
    (hstep : wmStepF2 L (runP K C n y) l g.s g.σ = .ok ((l', g'.s), g'.σ)) (hlive : LiveE g'.σ.store g'.s.t)
    (hh : HeadRegs b g'.σ.store g'.x.env (runP K C n y) l' g'.s q) (hw : HwOK (runP K C n y) b l' g'.s g'.w) : Did L K C wm n y t b l g l' g' q where
  step := hstep
  live := hlive
  paid := fun h => absurd h (by rintro (h | h) <;> contradiction)
  round := fun h => absurd h h1
  rbp := h.rbp
  rsp := h.rsp
  df := h.df
  r14 := h.r14
  r15 := h.r15
  head := hh
  hw := hw
  rep := h.rep
  geom := h.geom
  ext := h.ext
  fuel := h.fuel
  pads := h.pads
  note := h.note.at

omit [XHost] in
/-- The header at the state behind a call that worked on the area. -/
theorem HwOK.area {P : WmP} {b : BitVec 64} {l : Lab} {s : MS} {w : HW} (h : HwOK P b l s w) {A' : Area} (hA : A'.nx = s.A.nx) (nt' : BitVec 64) :
    HwOK P b l { s with A := A' } { w with nt := nt' } where
  d := h.d
  want := h.want
  sn := h.sn
  i := h.i
  mode := h.mode
  rk := h.rk
  sb := h.sb
  nx := fun hl => by show w.nx = _; rw [h.nx hl, ← hA]
  c := h.c
  u := h.u
  l := h.l

/-- The header's words but the walk's note. -/
def HwRest (b : BitVec 64) (w : HW) : SepProp :=
  (b ↦₆₄ w.d) ∗ ((b + 8#64) ↦₆₄ w.want) ∗ ((b + 16#64) ↦₆₄ w.sn) ∗ ((b + 24#64) ↦₆₄ w.i) ∗ ((b + 32#64) ↦₆₄ w.sb) ∗ ((b + 40#64) ↦₆₄ w.nx) ∗
    ((b + 48#64) ↦₆₄ w.c) ∗ ((b + 64#64) ↦₆₄ w.l) ∗ ((b + 72#64) ↦₆₄ w.w72) ∗ ((b + 80#64) ↦₆₄ w.w80) ∗
    ((b + 88#64) ↦₆₄ w.w88) ∗ ((b + 96#64) ↦₆₄ w.w96) ∗ ((b + 104#64) ↦₆₄ w.mode) ∗ ((b + 112#64) ↦₆₄ w.u) ∗ ((b + 120#64) ↦₆₄ w.rk)

omit [XHost] in
theorem hwC_note (b : BitVec 64) (w : HW) : HwC b w = ((b + 56#64) ↦₆₄ w.nt) ∗ HwRest b w := by
  simp only [HwC, HwRest, sepConj_left_comm _ ((b + 56#64) ↦₆₄ w.nt)]

/-- The slots' words from the slot `i` on, at a register that holds its address. -/
theorem hp_at {b r : BitVec 64} {A : Area} (hA : A.Wf) {i : Nat} (hi : i < 1024) (hr : r = slotAt b i) (hacc : WrOK b 24880) :
    X86WP.Heap.pointsToWords32 (b + 128#64) A.hp = X86WP.Heap.pointsToWords32 (b + 128#64) (A.hp.take i) ∗ X86WP.Heap.pointsToWords32 r (A.hp.drop i) ∧
      WrOK r (4 * (A.hp.drop i).length) ∧ (A.hp.drop i).length = 2048 - i := by
  have hl : (A.hp.drop i).length = 2048 - i := by rw [List.length_drop, hA.hp]
  refine ⟨by rw [hr]; exact hp_split b hA hi, ?_, hl⟩
  rw [hr]
  refine hacc.within ?_
  rw [slotAt, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, hl]
  unfold Area.off; omega

set_option maxHeartbeats 1000000 in
/-- **`wm_force` called on the way**, at the slot `i`. -/
theorem wpS_force {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (hcal : Callees W K C lr wm n y) {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {g' : G W} (w : Way wm y t b g g' s)
    (hA : g'.s.A.Wf)
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr (Kraken.Labels.label! "wm_force").toBitVec)
    (hmem : P ⊢ Mem y R ra t b g') {i : Nat} (hdi : s.regs.rdi.toBitVec = slotAt b i) {bt hi : Nat} {X : ConLeche.Expr}
    (hslot : SlotR GdS (LvS y.fe) g'.σ.store g'.s.A g'.s.sb bt hi i X) {post : MachineState → Prop} (hpost : EndsAt t R post) (hE : ∀ a s, post ⟨s, a⟩ → E a s)
    (hret : ∀ (s' : MachineData) (v : Handle) (A' : Area) (nt' : BitVec 64) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat),
      (runP K C n y).C.force g'.s.A i g'.σ = .ok ((v, A'), σ') → Built GdS (LvS y.fe) bt g'.s.A g'.σ A' σ' → σ'.store.decodeE v = some X → v ≠ 0 → A'.h i = v →
      ((afterCall s s').regs.rax.toBitVec.setWidth 32).toNat = v →
      Way wm y t b g { s := { g'.s with A := A' }, σ := σ', x := x', φ := φ', w := { g'.w with nt := nt' } } (afterCall s s') → φ' ≤ g'.φ →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (Mem y R ra t b { s := { g'.s with A := A' }, σ := σ', x := x', φ := φ', w := { g'.w with nt := nt' } }))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  obtain ⟨hal, hlo, harea⟩ := h.stk w.rsp (u := 0) (by decide)
  have h14 : s.regs.r14.toBitVec = y.S := by rw [w.r14]; exact h.run.h14
  have h15 : s.regs.r15.toBitVec = y.B := by rw [w.r15]; exact h.run.h15
  refine wpS_callA (KView.withEnv W) htgt (hcal.force s.regs.rsp.toBitVec.toNat)
    ⟨y.S, y.B, y.fe, g'.x, g'.σ, g'.φ, y.e, y.lo, y.lim, ⟨i, b, g'.s.A, g'.w.nt, g'.s.sb⟩⟩ (F := HwRest b g'.w ∗ (WFrame ra t ∗ R))
    ?_ h14 h15 w.rbp ?_ w.rep (Nat.le_trans (Nat.le_trans w.fuel h.fuel) h.run.top) h.run.slack hlo ⟨bt, hi, X, hslot⟩ hA (Nat.le_add_right _ _) w.note
    (KAcc.of_geom h.acc w.geom) h.run.acc harea hal w.df ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    simp only [Mem, ArAt, hwC_note]
    rw [w.rsp]
    xent
  · show s.regs.rdi.toBitVec = s.regs.rbp.toBitVec + _
    rw [hdi, w.rbp]; rfl
  · intro s' v A' nt' σ' x' φ' h1 h2 h3 h4 h5 h6 h7 h8
    have h1' : (runP K C n y).C.force g'.s.A i g'.σ = .ok ((v, A'), σ') := by rw [hcal.forceF]; exact h1
    obtain ⟨k1, k2, k3, k4⟩ := hcal.forceOK h1' w.rep.1.wf hA hslot
    refine wpS_conseq ?_ (hret s' v A' nt' σ' x' φ' h1' k1 k2 k3 k4 h2
      ⟨w.rbp, w.rsp, rfl, w.r14, w.r15, h3, KGeom.trans w.geom h4, w.ext.trans h5, Nat.le_trans h6 w.fuel, KPadsKept.trans w.ext h5 w.pads h7, h8⟩ h6)
    intro m hm
    refine Satisfies.mono ?_ hm
    simp only [Mem, ArAt, hwC_note]
    rw [w.rsp]
    simp only [HwRest]
    xent
  · intro ra' a' s' hg hm'
    exact hE _ _ (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg w.r14 w.r15 Kept.intro) (any_absorb (any_absorb hm')))

/-- The knot form with one fact more at the entry, about all that the caller gives. -/
def rmCP (V : KView) {α β : Type} (sig : KSig α β) (pf : KArgs V α → Prop) (m : α → EnvV → Bool → RM β) (n : Nat) : Contract (KArgs V α) :=
  { rmC V sig m n with args := fun a t => (rmC V sig m n).args a t ∧ pf a }

variable (V : KView) in
/-- Its call rule. -/
theorem wpS_callKP {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : ConLecheX86.Prove.F7.KSig β γ} {pf : KArgs V β → Prop} {m : β → EnvV → Bool → RM γ} {n : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (rmCP V sig pf m n).Meets 0 f) (y : KArgs V β)
    (hmem : P ⊢ KAt V y y.x y.φ (sig.xcells y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem) (hxi : pf y)
    (hrep : KRep V y.fe y.x y.σ) (hn : y.φ ≤ n) (htop : y.φ ≤ ConLecheX86.Prove.F7.fuelTop)
    (hlo : y.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc V y.S y.B y.x) (hxacc : sig.xacc y.a) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg V) (φ' : Nat),
      m y.a y.fe y.e y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → KRep V y.fe x' σ' →
      KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt V y x' φ' (sig.xcells y.a) s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := ConLecheX86.Prove.F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((KCells V y.S y.B y.x ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ sig.xcells y.a ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [KAt]
    rw [hsplit]
    xent
  ·
    refine ⟨⟨?_, ?_, hregs, hrep, hn, htop, hlo, ?_⟩, hxi⟩
    · rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h14
    · rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  ·
    intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [rmCP, rmC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hext, hφ, hext_pk⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' hm hres hrep' hgeom hext hφ hext_pk mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [KAt, Reg64s.get64]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  ·
    refine ⟨hacc, hxacc, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

set_option maxHeartbeats 1000000 in
/-- **A routine in the knot form called on the way**, one that asks for a fact of its own at the entry. -/
theorem wpS_knotP {α β : Type} {sig : KSig α β} {pf : KArgs (KView.withEnv W) α → Prop} {m : α → EnvV → Bool → RM β} {f : Int64}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (hf : (rmCP (KView.withEnv W) sig pf m n).Meets 0 f) (a : α) (hx : sig.xcells a = SepProp.emp) (hxa : sig.xacc a) (hu : sig.need + 48 ≤ cStackSlack)
    {l : Lab} (hl : l ≠ .round) {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {g' : G W} (w : Way wm y t b g g' s)
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hmem : P ⊢ Mem y R ra t b g') (hregs : sig.regs g'.σ a (callEntry s 0).noMem) (hxi : pf ⟨y.S, y.B, y.fe, g'.x, g'.σ, g'.φ, y.e, y.lo, y.lim, a⟩) (hnt : g'.w.nt = 0#64)
    {post : MachineState → Prop} (hpost : EndsAt t R post) (hE : ∀ a s, post ⟨s, a⟩ → E a s)
    (hret : ∀ (s' : MachineData) (v : β) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat),
      m a y.fe y.e g'.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → g'.σ.store.Ext σ'.store → φ' ≤ g'.φ →
      Way wm y t b g { g' with σ := σ', x := x', φ := φ' } (afterCall s s') →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (Mem y R ra t b { g' with σ := σ', x := x', φ := φ' }))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  obtain ⟨hal, hlo, harea⟩ := h.stk w.rsp (u := sig.need) hu
  have h14 : s.regs.r14.toBitVec = y.S := by rw [w.r14]; exact h.run.h14
  have h15 : s.regs.r15.toBitVec = y.B := by rw [w.r15]; exact h.run.h15
  refine wpS_callKP (KView.withEnv W) htgt hf ⟨y.S, y.B, y.fe, g'.x, g'.σ, g'.φ, y.e, y.lo, y.lim, a⟩
    (F := (HwC b g'.w ∗ AreaC b g'.s.A) ∗ (WFrame ra t ∗ R)) ?_ h14 h15 hregs hxi w.rep (Nat.le_trans w.fuel (h.le_n hl))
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

/-- **A routine in the knot form called on the way.** -/
theorem wpS_knot {α β : Type} {sig : KSig α β} {xi : α → KImg (KView.withEnv W) → Prop} {m : α → EnvV → Bool → RM β} {f : Int64}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (hf : (rmCX (KView.withEnv W) sig xi m n).Meets 0 f) (a : α) (hx : sig.xcells a = SepProp.emp) (hxa : sig.xacc a) (hu : sig.need + 48 ≤ cStackSlack)
    {l : Lab} (hl : l ≠ .round) {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {g' : G W} (w : Way wm y t b g g' s)
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hmem : P ⊢ Mem y R ra t b g') (hregs : sig.regs g'.σ a (callEntry s 0).noMem) (hxi : xi a g'.x) (hnt : g'.w.nt = 0#64)
    {post : MachineState → Prop} (hpost : EndsAt t R post) (hE : ∀ a s, post ⟨s, a⟩ → E a s)
    (hret : ∀ (s' : MachineData) (v : β) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat),
      m a y.fe y.e g'.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → g'.σ.store.Ext σ'.store → φ' ≤ g'.φ →
      Way wm y t b g { g' with σ := σ', x := x', φ := φ' } (afterCall s s') →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (Mem y R ra t b { g' with σ := σ', x := x', φ := φ' }))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) :=
  wpS_knotP (pf := fun a => xi a.a a.x) hf a hx hxa hu hl h w htgt hmem hregs hxi hnt hpost hE hret

end

end ConLecheX86.F2.Prove.Head
