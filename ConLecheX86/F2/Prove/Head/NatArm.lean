import ConLecheX86.F2.Prove.Head.RoomCall
import ConLecheX86.F2.Prove.Head.ArmBase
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

theorem set2_get (l : List (BitVec 32)) (p : Nat) (x z : BitVec 32) (hb : p + 1 < l.length) :
    ((l.set p x).set (p + 1) z).getD (p + 1) 0#32 = z ∧ ((l.set p x).set (p + 1) z).getD p 0#32 = x := by
  constructor
  · rw [getD_set_u32, ite_eq_left ⟨rfl, by rw [List.length_set]; exact hb⟩]
  · rw [getD_set_u32, ite_eq_right (by omega), getD_set_u32, ite_eq_left ⟨rfl, by omega⟩]

/-- Eight bytes written over the slots `i` and `i + 1`. -/
theorem MemWr.slot2 {P F : SepProp} {ea b : BitVec 64} {A : Area} {i : Nat} {x z : BitVec 32} (hs : ea = slotAt b i) (h : P ⊢ AreaC b A ∗ F) (hw : A.Wf)
    (hi : i + 1 < 1024) : X86WP.MemWr (Satisfies P) ea .W64 (z ++ x) (Satisfies (AreaC b ((A.setH i x.toNat).setH (i + 1) z.toNat) ∗ F)) := by
  subst hs
  have h1 := area_split h
  have hb1 : i + 1 < A.hp.length := by rw [hw.hp]; omega
  rw [ConLecheX86.F2.Flush.Rehash.words32_pair _ _ _ hb1, sepConj_assoc, ← slotAt_word] at h1
  refine X86WP.Heap.MemWr.weaken (MemWr.of_pts64 (v := z ++ x) h1) ?_
  intro m hm
  simp only [AreaC, Area.setH, BitVec.ofNat_toNat, BitVec.setWidth_eq, sepConj_assoc]
  have hl2 : ((A.hp.set i x).set (i + 1) z).length = A.hp.length := by simp only [List.length_set]
  rw [ConLecheX86.F2.Flush.Rehash.words32_pair (b + 128#64) _ i (by rw [hl2]; exact hb1), sepConj_assoc, ← slotAt_word]
  have t1 : ((A.hp.set i x).set (i + 1) z).take i = A.hp.take i := by rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega)]
  have t2 : ((A.hp.set i x).set (i + 1) z).drop (i + 1 + 1) = A.hp.drop (i + 1 + 1) := by rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]
  have t3 := set2_get A.hp i x z hb1
  rw [t1, t2, t3.1, t3.2]
  refine Satisfies.mono ?_ hm
  xent

@[xside] theorem MemWr.slotPair {P F : SepProp} {ea e b v : BitVec 64} {A : Area} {i : Nat} {x z : BitVec 32} (hk : ea = e) (hs : IsSlot e b i) (hv : v = z ++ x)
    (h : P ⊢ AreaC b A ∗ F) (hw : A.Wf) (hi : i + 1 < 1024) :
    X86WP.MemWr (Satisfies P) ea .W64 v (Satisfies (AreaC b ((A.setH i x.toNat).setH (i + 1) z.toNat) ∗ F)) := by
  subst hv; exact MemWr.slot2 (hk.trans hs.eq) h hw hi

/-! ## The area's other words do not matter -/

/-- **Any area with the same two ends of the arguments.** -/
theorem twin_lost {st : Store} {s : MS} {A₂ A' : Area} (h : Twin st .clink s A₂) (hnx : s.A.nx = Area.recLo) (hA : A'.Wf) (hnx' : A'.nx = Area.recLo)
    (hs : ∀ i, s.a ≤ i → i < s.sb → A'.h i = s.A.h i ∧ s.A.h i ≠ 0 ∧ i < Area.nSlots) (hm : s.mode ≤ 1) (h0 : st.lbr s.t = 0) : Twin st .clink { s with A := A' } A₂ := by
  obtain ⟨E, O, tw⟩ := h.tw (by decide)
  refine Tw.twin (E := fun i => s.a ≤ i ∧ i < s.sb) (O := fun _ => False) ⟨⟨hA, tw.sim.wf₂, ?_, fun ho hk => ?_, fun {i} hi => ?_, fun h => h.elim⟩, fun i h1 h2 => ⟨h1, h2⟩, .none hm,
    fun _ => ⟨(tw.hd rfl).1, fun j hj => absurd hj (by rw [h0]; exact Nat.not_lt_zero _)⟩⟩ (by decide)
  · show A₂.nx = A'.nx
    rw [tw.sim.nx, hnx, hnx']
  · have h1 := ho.lo
    have h2 : _ + 16 ≤ A'.nx := ho.hi
    rw [hnx'] at h2; omega
  · obtain ⟨g1, g2, g3⟩ := hs i hi.1 hi.2
    refine ⟨g3, ?_, fun hz => absurd (show A'.h i = 0 from hz) (by rw [g1]; exact g2)⟩
    show A₂.h i = A'.h i
    rw [g1]; exact (tw.sim.slot (tw.args i hi.1 hi.2)).2.1

section
variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- **The facts at `wm_run__c_link` over another area** with the same arguments, all nodes: outside every frame, no record made, no note. -/
theorem Facts.lost {g : G W} {q : MachineData} (h : Facts L hs K C wm n y t b M .clink g q) {A' : Area} (hnx : g.s.A.nx = Area.recLo) (hA : A'.Wf) (hnx' : A'.nx = Area.recLo)
    (hsl : ∀ i, g.s.a ≤ i → i < g.s.sb → A'.h i = g.s.A.h i ∧ g.s.A.h i ≠ 0) (hm : g.s.mode = 0) (hnt : g.w.nt = 0#64) {c us : Handle}
    (hv : g.σ.store.viewE? g.s.t = some (.const c us)) : Facts L hs K C wm n y t b M .clink { g with s := { g.s with A := A' } } q where
  run := h.run
  rbp := h.rbp
  rsp := h.rsp
  df := h.df
  kept := h.kept
  r14 := h.r14
  r15 := h.r15
  head := h.head
  hw := { d := h.hw.d, want := h.hw.want, sn := h.hw.sn, i := h.hw.i, mode := h.hw.mode, rk := h.hw.rk, sb := h.hw.sb, nx := fun e => by rw [h.hw.nx e, hnx]; show _ = BitVec.ofNat 64 A'.nx; rw [hnx'],
          c := h.hw.c, u := h.hw.u, l := h.hw.l }
  rep := h.rep
  geom := h.geom
  ext := h.ext
  fuel := h.fuel
  rank := h.rank
  mn := h.mn
  units := h.units
  pads := h.pads
  acc := h.acc
  safe := by
    obtain ⟨hd, has⟩ := h.safe.at'.1.hd h.rep.1.wf
    have hsb := h.safe.sb
    have h0 : g.σ.store.lbr g.s.t = 0 := lbr_const h.rep.1.wf hv
    refine Base.safe ⟨hA, h.safe.a, h.safe.sb, h.safe.e, h.safe.c, h.safe.u, h.safe.want, .none (show g.s.mode ≤ 1 by omega), h.safe.run0⟩ ⟨?_, h.safe.at'.2⟩
    refine Hd.headR h.rep.1.wf ⟨hd.dec, hd.sat, .inl h0, fun j hj => absurd hj (by show ¬ j < g.σ.store.lbr g.s.t; rw [h0]; exact Nat.not_lt_zero _)⟩ ⟨h.safe.a, fun i h1 h2 => ?_⟩
    obtain ⟨g1, g2⟩ := hsl i h1 h2
    have g3 : i < Area.nSlots := Nat.lt_of_lt_of_le h2 hsb
    obtain ⟨X, hX⟩ := has.sl i h1 h2
    cases hX with
    | node _ _ k1 k2 => exact ⟨X, .node g3 (by show A'.h i ≠ 0; rw [g1]; exact g2) (by show g.σ.store.decodeE (A'.h i) = _; rw [g1]; exact k1) k2⟩
    | rcd _ k0 _ _ _ => exact absurd k0 g2
  note := by show NoteOK wm _ g.w.nt _ _ _; rw [hnt]; exact NoteOK.zero
  eq := by
    obtain ⟨A₂, ht, e⟩ := h.eq
    exact ⟨A₂, twin_lost ht hnx hA hnx' (fun i h1 h2 => ⟨(hsl i h1 h2).1, (hsl i h1 h2).2, Nat.lt_of_lt_of_le h2 h.safe.sb⟩) (show g.s.mode ≤ 1 by omega) (lbr_const h.rep.1.wf hv), e⟩

variable (hs) in
/-- `MemT` with the area's bytes as the words of `A`. -/
def MemTA (T : BitVec 64) (A : Area) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W) : SepProp :=
  (hs.kRest y.S y.B g.x ∗ ((y.S + 680#64) ↦₆₄ T) ∗ ((y.S + 688#64) ↦₆₄ (hs.stk g.x).lim) ∗
      memRegion (hs.stk g.x).top ((hs.stk g.x).lim.toNat - (hs.stk g.x).top.toNat)) ∗ KnotWords y.S y.lim g.φ y.e ∗
    memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ (HwC b g.w ∗ AreaC b A) ∗ (WFrame ra t ∗ R)

variable (hs) in
/-- The bytes are some area's words. -/
theorem memT_area {T : BitVec 64} {g : G W} : MemT hs T y R ra t b g ⊢
    ∃∗ A : Area, ⌜A.hp.length = 2048 ∧ A.rc.length = 4140 ∧ A.nx = Area.recLo⌝ ∗ MemTA hs T A y R ra t b g := by
  unfold MemT
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (bytes_area b Area.recLo)))))) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  intro h hh
  obtain ⟨A, hh⟩ := hh
  refine ⟨A, ?_⟩
  dsimp only at hh ⊢
  have e : ∀ (P1 P2 P3 P4 P5 P6 : SepProp) (x : Prop), P1 ∗ P2 ∗ P3 ∗ (P4 ∗ ⌜x⌝ ∗ P5) ∗ P6 = ⌜x⌝ ∗ (P1 ∗ P2 ∗ P3 ∗ (P4 ∗ P5) ∗ P6) := by intros; ac_rfl
  rw [e] at hh
  exact hh

variable (hs) in
theorem memTA_memT {T : BitVec 64} {A : Area} {g : G W} (h1 : A.hp.length = 2048) (h2 : A.rc.length = 4140) : MemTA hs T A y R ra t b g ⊢ MemT hs T y R ra t b g :=
  sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (area_bytes h1 h2)))))

variable (hs) in
/-- With the top at its place it is the memory of a cut. -/
theorem memTA_mem {A : Area} {g : G W} : MemTA hs (hs.stk g.x).top A y R ra t b g = Mem y R ra t b { g with s := { g.s with A := A } } := by
  unfold MemTA Mem
  rw [hs.kcells_eq, XStk.cells]

/-- **An exit to `wm_run__c_link` whose area is not the model's**: both hold the arguments, nodes, and no record. -/
theorem exit_lost (hk : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) {post : MachineState → Prop} {n₀ : Nat} {g : G W}
    {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀) (hm : wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1) {q : MachineData} {A : DataMem → Prop} {c us : Handle}
    (hd : ∀ m, A m → ∃ (g' : G W) (A' : Area), Did L K C wm n y t b .disp g .clink g' { q with dmem := m } ∧ g'.s.A.nx = Area.recLo ∧ A'.Wf ∧ A'.nx = Area.recLo ∧
      (∀ i, g'.s.a ≤ i → i < g'.s.sb → A'.h i = g'.s.A.h i ∧ g'.s.A.h i ≠ 0) ∧ g'.s.mode = 0 ∧ g'.w.nt = 0#64 ∧ g'.σ.store.viewE? g'.s.t = some (.const c us) ∧
      SepProp.Satisfies (Mem y R ra t b { g' with s := { g'.s with A := A' } }) m) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__c_link") q A := by
  intro m hmm
  obtain ⟨g', A', h1, k1, k2, k3, k4, k5, k6, k7, k8⟩ := hd m hmm
  have h3 := hf h.safe h.rep.1.wf (tabOK_of_rep h.rep) h1.step h1.ext h1.rep.1.wf h1.live h1.fuel (fun e => by have := h1.paid e; omega)
  have e : wmMeas g'.σ.store g'.φ .clink { g'.s with A := A' } = wmMeas g'.σ.store g'.φ .clink g'.s := rfl
  exact Runs.done (Or.inr ⟨.lab .clink { g' with s := { g'.s with A := A' } }, rfl, ⟨(h1.facts hk h).lost k1 k2 k3 k4 k5 k6 k7, k8⟩,
    by show wmMeas g'.σ.store g'.φ .clink { g'.s with A := A' } < n₀; rw [e]; omega⟩)

end

end ConLecheX86.F2.Prove.Head
