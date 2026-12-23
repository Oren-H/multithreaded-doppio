import ConLecheX86.F2.Prove.F11.G4.P0bCLFacts
import ConLecheX86.F2.Prove.F11.G4.P0bGFacts
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bCuts
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G4
open ConLecheX86.Prove.F11.G4.P0b hiding closeLamsC genRuleC
open ConLecheX86.F2.Prove.F11.G4.P0b ConLecheX86.F2.Prove.F11.G4.P0bCuts
open ConLecheX86.Prove.F11.G4.P0bCuts hiding CCut CDone CFrame CG CallsRegs Cp1Regs Cp2Regs DomRegs GCut GDone GFrame GG GHit GState HitRegs LamsRegs PvRegs RofRegs callsMeas callsRm ccuts clCode clCode_of clM clMem clR closeLamsGo_eq cpRm domRest domRest_done domRest_step domRest_step' domRest_zero domsGo domsGo_length gMem gSlots gcuts grFromCalls grFromPV grM grTail lamsFold lamsFold_snoc lamsFold_take_succ nF pvF pvRm rP rofRm
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4

namespace ConLecheX86.F2.Prove.F11.G4.P0bRPv
open_if_ns ConLecheX86.Prove

/-! ## Replacing the bytes of an owned array inside an exact owned region -/

theorem bytes_disj_swap {A : BitVec 64} {bs bs' : List (BitVec 8)} (hl : bs'.length = bs.length) {K : Heap}
    (hd : (Heap.bytesK .rw A bs).Disjoint K) : (Heap.bytesK .rw A bs').Disjoint K := by
  refine ⟨fun x => ?_, fun x => Or.inl rfl⟩
  by_cases hx : (x - A).toNat < bs.length
  · have h1 := hd.1 x
    simp only [Heap.bytesK, dif_pos hx] at h1
    rcases h1 with h1 | h1 | ⟨b, h1, -⟩
    · exact absurd h1 (by simp)
    · exact Or.inr (Or.inl h1)
    · cases h1
  · left
    simp only [Heap.bytesK, dif_neg (show ¬ (x - A).toNat < bs'.length by omega)]

theorem region_swap {A rt : BitVec 64} {n : Nat} {bs bs' : List (BitVec 8)} (hl : bs'.length = bs.length)
    {K : Heap} (hr : (memRegion rt n).holds ((Heap.bytesK .rw A bs).union K)) :
    (memRegion rt n).holds ((Heap.bytesK .rw A bs').union K) := by
  obtain ⟨f, hf⟩ := hr
  have hp := congrArg Heap.phys hf
  have hm := congrArg Heap.mapped hf
  refine ⟨fun x => if hx : (x - A).toNat < bs'.length then bs'[(x - A).toNat] else f x, ?_⟩
  show _ = regionHeap rt n _
  apply Heap.ext
  · funext x
    have hpx := congrFun hp x
    simp only [Heap.union_phys, regionHeap] at hpx ⊢
    by_cases hx : (x - A).toNat < bs'.length
    · have hx' : (x - A).toNat < bs.length := by omega
      simp only [Heap.bytesK, dif_pos hx', Option.some_or] at hpx
      simp only [Heap.bytesK, dif_pos hx, Option.some_or]
      by_cases hin : InRegion rt n x
      · simp [hin, hx]
      · simp [hin] at hpx
    · have hx' : ¬ (x - A).toNat < bs.length := by omega
      simp only [Heap.bytesK, dif_neg hx', Option.none_or] at hpx
      simp only [Heap.bytesK, dif_neg hx, Option.none_or]
      try simp only [hx, dite_false]
      exact hpx
  · funext x
    have hmx := congrFun hm x
    simp only [Heap.union_mapped, Heap.bytesK_mapped] at hmx ⊢
    exact hmx

/-- **The bytes of an owned array beside `K`, inside an exact owned region, may be replaced.** -/
theorem bytes_frame_swap {A rt : BitVec 64} {n : Nat} {bs bs' : List (BitVec 8)} (hl : bs'.length = bs.length)
    {K : SepProp} (h : ((A ↦ₛ bs) ∗ K) ⊢ memRegion rt n) : ((A ↦ₛ bs') ∗ K) ⊢ memRegion rt n := by
  intro hh hx
  obtain ⟨h1, h2, hd, rfl, h1x, h2k⟩ := hx
  obtain ⟨hlen, rfl⟩ := pointsToBytes_holds.1 h1x
  have hd0 : (Heap.bytesK .rw A bs).Disjoint h2 := bytes_disj_swap hl.symm hd
  have hr := h _ ⟨_, h2, hd0, rfl, pointsToBytes_holds.2 ⟨by omega, rfl⟩, h2k⟩
  exact region_swap hl hr

/-! ## u32 lists as bytes -/

/-- The bytes of a u32 list, little-endian. -/
def w32bytes : List (BitVec 32) → List (BitVec 8)
  | [] => []
  | v :: vs => bytesW .W32 v ++ w32bytes vs

theorem w32bytes_length (vs : List (BitVec 32)) : (w32bytes vs).length = 4 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [w32bytes, List.length_append, bytesW_length, ih, List.length_cons]
    show 4 + 4 * vs.length = 4 * (vs.length + 1); omega

theorem ptw32_eq_bytes (A : BitVec 64) (vs : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 A vs = (A ↦ₛ w32bytes vs) := by
  induction vs generalizing A with
  | nil => rfl
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, w32bytes, pointsToBytes_append, ih,
      ← ptsW_eq .W32 A v, bytesW_length]
    rfl

/-- **A u32 list inside the room's records rewritten with one of the same length** (the records `F ∗ list` with the
remainder `J` still make up the bytes `[rt, rt')`). -/
theorem w32_room_swap {F J : SepProp} {A rt : BitVec 64} {n : Nat} {vs vs' : List (BitVec 32)}
    (hl : vs'.length = vs.length)
    (h : (F ∗ ConLecheX86.Prove.Store.pointsToWords32 A vs) ∗ J ⊢ memRegion rt n) :
    (F ∗ ConLecheX86.Prove.Store.pointsToWords32 A vs') ∗ J ⊢ memRegion rt n := by
  have e : ∀ X : SepProp, (F ∗ X) ∗ J = X ∗ (F ∗ J) := fun X => by ac_rfl
  rw [e, ptw32_eq_bytes] at h ⊢
  exact bytes_frame_swap (by rw [w32bytes_length, w32bytes_length, hl]) h

/-! ## An owned u32 list around the cell at an index register -/

/-! ## Existentials with a pure fact, as a subtype (opened in one step) -/

theorem sat_ex {α : Sort _} {P : α → SepProp} {m : Mem 64} : (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x :=
  ⟨fun ⟨h, ⟨x, hx⟩, hk⟩ => ⟨x, h, hx, hk⟩, fun ⟨x, h, hx, hk⟩ => ⟨h, ⟨x, hx⟩, hk⟩⟩

theorem sepExists_pure_eq {α : Type _} (p : α → Prop) (P : α → SepProp) :
    (∃∗ x, ⌜p x⌝ ∗ P x) = ∃∗ y : {x // p x}, P y.1 := by
  ext h; constructor
  · rintro ⟨x, hx⟩; dsimp only at hx; rw [pure_sepConj] at hx; exact ⟨⟨x, hx.1⟩, hx.2⟩
  · rintro ⟨⟨x, hpx⟩, hx⟩; refine ⟨x, ?_⟩; dsimp only; rw [pure_sepConj]; exact ⟨hpx, hx⟩

theorem hsRO_sub [XHost] (L : BitVec 64) (hs : List Handle) :
    HsRO L hs = ∃∗ y : {vs : List (BitVec 32) // vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)},
      ConLecheX86.Prove.F9.pointsToWords32RO L y.1 := by
  unfold HsRO; exact sepExists_pure_eq _ _

theorem roomHas_sub (rt rt' : BitVec 64) (R : SepProp) :
    P2.RoomHas rt rt' R = ∃∗ y : {J : SepProp // R ∗ J ⊢ memRegion rt (rt'.toNat - rt.toNat)}, R ∗ y.1 := by
  unfold P2.RoomHas; exact sepExists_pure_eq _ _

theorem hsOut_sub [XHost] (L : BitVec 64) (hs : List Handle) :
    P1.HsOut L hs = ∃∗ y : {vs : List (BitVec 32) // vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)},
      X86WP.Heap.pointsToWords32 L y.1 := by
  unfold P1.HsOut; exact sepExists_pure_eq _ _

/-! ## The model at the cut `pv` -/

section Model

variable (T : TierI)

theorem pvF_lt (g : ClassGen) {i : Nat} (hi : i < g.nP) (hp : g.params.length = g.nP) (σ : RState) :
    pvF T g i σ = .ok (g.params.getD i 0, σ) := by
  unfold pvF
  rw [if_pos hi]
  unfold exprGetDF2
  rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem pvF_ge (g : ClassGen) {i : Nat} (hi : ¬ i < g.nP) :
    pvF T g i = @ClassGen.slotVarF2 RState T.I g (i - g.nP) := by
  unfold pvF; rw [if_neg hi]

variable [XHost]

/-- The model at `pv`, one prefix variable on. -/
theorem grFromPV_step (a : IArgs T GrA) (s : Nat) (fvs ws pv : List Handle) {i : Nat} (hi : i < rP T a)
    {σ σ1 : RState} {v : Handle} (hv : pvF T a.a.g i σ = .ok (v, σ1)) :
    grFromPV T a s fvs ws pv i σ = grFromPV T a s fvs ws (pv ++ [v]) (i + 1) σ1 := by
  unfold grFromPV
  have e : (List.range a.a.g.pre.length).drop i = i :: (List.range a.a.g.pre.length).drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by simp only [List.length_range]; exact hi), List.getElem_range]
  rw [e, List.mapM_cons]
  simp only [bind_assoc, pure_bind]
  rw [RM.bind_ok hv]
  simp only [List.append_assoc, List.singleton_append]

/-- The model at `pv` after the last prefix variable: the model at `calls` before the first field. -/
theorem grFromPV_end (a : IArgs T GrA) (s : Nat) (fvs ws pv : List Handle) :
    grFromPV T a s fvs ws pv (rP T a) = grFromCalls T a s fvs ws pv 0 [] := by
  unfold grFromPV
  rw [List.drop_eq_nil_of_le (by simp only [List.length_range]; exact Nat.le_refl _), List.mapM_nil]
  simp only [pure_bind, List.append_nil]

theorem GDone.pv_step {a : IArgs T GrA} {s : Nat} {fvs ws pv : List Handle} {i : Nat} (hi : i < rP T a)
    {σ σ1 : RState} {v : Handle} (hd : GDone T a (grFromPV T a s fvs ws pv i) σ)
    (hv : pvF T a.a.g i σ = .ok (v, σ1)) : GDone T a (grFromPV T a s fvs ws (pv ++ [v]) (i + 1)) σ1 :=
  fun v' σ' h => hd v' σ' ((grFromPV_step T a s fvs ws pv hi hv).trans h)

end Model

/-! ## Small facts of the memory assertion -/

section Small

variable [XHost]

/-- A pure fact of the memory assertion, read without changing the assertion. -/
theorem wpS_sat_fact {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (he : P ⊢ ⌜φ⌝ ∗ anyHeap)
    (h : φ → wpS p Q E s (SepProp.Satisfies P)) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m hm

omit [XHost] in
theorem pa_here {φ : Prop} {Q : SepProp} : (⌜φ⌝ ∗ Q) ⊢ ⌜φ⌝ ∗ anyHeap := sepConj_mono_right (entails_anyHeap _)

omit [XHost] in
theorem pa_r {φ : Prop} {P Q : SepProp} (h : Q ⊢ ⌜φ⌝ ∗ anyHeap) : (P ∗ Q) ⊢ ⌜φ⌝ ∗ anyHeap := by
  refine entails_trans (sepConj_mono_right h) ?_
  rw [sepConj_pure_left_comm]
  exact sepConj_mono_right (entails_anyHeap _)

omit [XHost] in
theorem pa_l {φ : Prop} {P Q : SepProp} (h : P ⊢ ⌜φ⌝ ∗ anyHeap) : (P ∗ Q) ⊢ ⌜φ⌝ ∗ anyHeap := by
  rw [sepConj_comm]; exact pa_r h

omit [XHost] in
/-- The store family's u32 list is the heap layer's (the same definition). -/
theorem st_w32 (a : BitVec 64) (vs : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 a vs = X86WP.Heap.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih => rw [Store.pointsToWords32_cons, ih]; rfl

omit [XHost] in
theorem tn64_32 (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := x.isLt; omega)

end Small

/-! ## The registers at the cut `pv`, one prefix variable on -/

section Regs

variable [XHost] (T : TierI)

/-- The ghost at `pv` one prefix variable on: the state `σ'`, image `x'`, fuel `φ'`, room top `rt'`, the variable
`v` (its word `w` in P at `i`), `[56] := [56] + 1`. -/
def pvNext (g : GG T) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64) (v : Handle) (w : BitVec 32) :
    GG T :=
  ⟨σ', x', φ', rt', g.lw.set 7 (g.lw.getD 7 0#64 + 1#64), g.s, g.fvs, g.ws, g.pv ++ [v], g.ihs, g.i + 1,
    g.w32.set g.i w, g.t, g.tele, g.xs, g.idx, g.iw⟩

omit [XHost] in
theorem lw_set_ne (lw : List (BitVec 64)) (x : BitVec 64) {j : Nat} (hj : j ≠ 7) :
    (lw.set 7 x).getD j 0#64 = lw.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]

theorem pvRegs_next {nd : Nat} {a : IArgs T GrA} {t s s' : MachineData} {g : GG T} (hpre : PvRegs T nd a t s g)
    (hsp : s'.regs.rsp = s.regs.rsp) (hbx : s'.regs.rbx = s.regs.rbx) (hbp : s'.regs.rbp = s.regs.rbp)
    (h12 : s'.regs.r12 = s.regs.r12) (h13 : s'.regs.r13 = s.regs.r13) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hkept : Kept t s')
    (hi : g.i < rP T a) (hb : rP T a < 2 ^ 64) {σ' : RState} {x' : KImg T.V} {φ' : Nat} {rt' : BitVec 64}
    {v : Handle} {w : BitVec 32}
    (hM : pvF T a.a.g g.i g.σ = .ok (v, σ')) (hrep : KRep T.V a.fe x' σ') (hgeo : IGeom T g.x x')
    (hka : KAcc T.V a.S a.B x') (hext : g.σ.store.Ext σ'.store) (hφ : φ' ≤ g.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ'.store g.x.img x'.img) (hrt : g.rt.toNat ≤ rt'.toNat)
    (hroom : IbRoomOK a.rb rt' a.rl) (hv : LiveE σ'.store v) (hw : w.toNat = v) :
    PvRegs T nd a t s' (pvNext T g σ' x' φ' rt' v w) := by
  obtain ⟨⟨htsp, hbx0, hbp0, h120, h130, h140, h150, -, -, hS, hB, hs0, hal16, hlwl, hlw0⟩,
    ⟨hrep0, hgeo0, hka0, hext0, hφ0, hext0_pk, hrt0, hroom0⟩, ⟨hs, hhit, hnohit, hfvl, hwsl, hfvlive, hwslive, hlw1⟩,
    hlw7, hile, hpvl, hpvlive, hw32l, hinP, hpre32, hdone⟩ := hpre
  have hi64 : (g.lw.getD 7 0#64 + 1#64).toNat = g.i + 1 := by
    rw [BitVec.toNat_add, hlw7]; simp only [BitVec.toNat_ofNat]
    omega
  have h7 : (g.lw.set 7 (g.lw.getD 7 0#64 + 1#64)).getD 7 0#64 = g.lw.getD 7 0#64 + 1#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : 7 < g.lw.length), Option.getD_some]
  refine ⟨⟨by rw [hsp]; exact htsp, by rw [hbx]; exact hbx0, by rw [hbp]; exact hbp0, by rw [h12]; exact h120,
      by rw [h13]; exact h130, by rw [h14]; exact h140, by rw [h15]; exact h150, hdf, hkept, hS, hB, hs0, hal16,
      by simp only [pvNext, List.length_set]; exact hlwl, by simp only [pvNext]; rw [lw_set_ne _ _ (by decide)]; exact hlw0⟩,
    ⟨hrep, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo0 hgeo, hka, hext0.trans hext, Nat.le_trans hφ hφ0, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext0 hext hext0_pk hext_pk), Nat.le_trans hrt0 hrt, hroom⟩,
    ⟨hs, hhit, hnohit, hfvl, hwsl, fun h hh => (hfvlive h hh).ext hext, fun h hh => (hwslive h hh).ext hext,
      by simp only [pvNext]; rw [lw_set_ne _ _ (by decide)]; exact hlw1⟩, ?_, by simp only [pvNext]; omega,
    by simp only [pvNext, List.length_append, List.length_singleton, hpvl], ?_,
    by simp only [pvNext, List.length_set]; exact hw32l, ?_, ?_, ?_⟩
  · simp only [pvNext]; rw [h7, hi64]
  · intro h hh
    simp only [pvNext, List.mem_append, List.mem_singleton] at hh
    rcases hh with hh | hh
    · exact (hpvlive h hh).ext hext
    · rw [hh]; exact hv
  · simp only [pvNext]; rw [lw_set_ne _ _ (by decide)]
    exact ⟨hinP.1, Nat.le_trans hinP.2 hrt⟩
  · intro j hj
    simp only [pvNext] at hj ⊢
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD,
        hpre32 j hj, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    · subst hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some, hw,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpvl, Nat.sub_self]
      rfl
  · exact GDone.pv_step T hi hdone hM

end Regs

section Room

variable [XHost]

omit [XHost] in
theorem add_ofNat_sub {a b : BitVec 64} (h : a.toNat ≤ b.toNat) : a + BitVec.ofNat 64 (b.toNat - a.toNat) = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  rw [Nat.mod_eq_of_lt (by omega : b.toNat - a.toNat < 2 ^ 64)]
  rw [show a.toNat + (b.toNat - a.toNat) = b.toNat by omega, Nat.mod_eq_of_lt this]

/-- Two adjacent regions `[a, b)`, `[b, c)` are `[a, c)`. -/
theorem region_join {a b c : BitVec 64} (hab : a.toNat ≤ b.toNat) (hbc : b.toNat ≤ c.toNat) :
    memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat) = memRegion a (c.toNat - a.toNat) := by
  have := c.isLt
  rw [show c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) by omega,
    memRegion_split _ _ _ (by omega), add_ofNat_sub hab]

/-- The room's records with the rest `J`, grown by the fresh bytes `[b, c)`. -/
theorem room_grow {Rm J : SepProp} {a b c : BitVec 64} (hab : a.toNat ≤ b.toNat) (hbc : b.toNat ≤ c.toNat)
    (hJ : Rm ∗ J ⊢ memRegion a (b.toNat - a.toNat)) :
    Rm ∗ (J ∗ memRegion b (c.toNat - b.toNat)) ⊢ memRegion a (c.toNat - a.toNat) := by
  rw [← sepConj_assoc, ← region_join hab hbc]; exact sepConj_mono_left hJ

/-- A CCT read-only, its pure facts as a subtype. -/
theorem cctRO_sub (A : BitVec 64) (x) :
    CctRO A x = ∃∗ y : {cw : List (BitVec 64) // CctOK x cw ∧ RdOK A 24 ∧ RdOK (cctKinds cw) (8 * x.kinds.length)},
      ((A ↦₆₄ᵣ* y.1) ∗ (cctKinds y.1 ↦₆₄ᵣ* x.kinds.map kindWord)) := by
  unfold CctRO; exact sepExists_pure_eq _ _

omit [XHost] in
theorem map_toNat_eq {w : List (BitVec 32)} {p : List Handle} (hl : w.length = p.length)
    (h : ∀ j, j < p.length → (w.getD j 0#32).toNat = p.getD j 0) : w.map BitVec.toNat = p := by
  apply List.ext_getElem (by rw [List.length_map, hl])
  intro j h1 h2
  have := h j h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this
  rw [List.getElem_map]; exact this

theorem pvd_room {H2 H3 J : SepProp} {L rtA rt : BitVec 64} {w32 w32' : List (BitVec 32)} {pv : List Handle}
    {n : Nat} (hJ : (H2 ∗ H3 ∗ ConLecheX86.Prove.Store.pointsToWords32 L w32) ∗ J ⊢
      memRegion rtA (rt.toNat - rtA.toNat))
    (hl : pv.length = w32.length) (hw' : w32'.length = n) (hn : round8 (4 * n) ≤ 2 ^ 64)
    (h1 : rtA.toNat ≤ rt.toNat)
    (h2 : (rt + BitVec.ofNat 64 (round8 (4 * n))).toNat = rt.toNat + round8 (4 * n)) :
    (H2 ∗ H3 ∗ P1.HsOut L pv ∗ ConLecheX86.Prove.Store.pointsToWords32 rt w32') ∗
        (J ∗ memRegion (rt + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n)) ⊢
      memRegion rtA ((rt + BitVec.ofNat 64 (round8 (4 * n))).toNat - rtA.toNat) := by
  have hB : ConLecheX86.Prove.Store.pointsToWords32 rt w32' ∗
      memRegion (rt + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n) ⊢ memRegion rt (round8 (4 * n)) := by
    rw [alloc_words rt n hn]
    refine entails_trans ?_ (sepExists_intro w32')
    exact pure_intro hw'
  rw [hsOut_sub]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun y => ?_
  obtain ⟨vs, hvs, -⟩ := y
  dsimp only
  have hvl : vs.length = w32.length := by rw [← hl, ← hvs, List.length_map]
  have hJ0 : ((H2 ∗ H3) ∗ ConLecheX86.Prove.Store.pointsToWords32 L w32) ∗ J ⊢
      memRegion rtA (rt.toNat - rtA.toNat) := by rw [sepConj_assoc H2 H3]; exact hJ
  have hA := w32_room_swap (vs' := vs) hvl hJ0
  rw [sepConj_assoc H2 H3] at hA
  rw [← st_w32, ← region_join h1 (by omega : rt.toNat ≤ (rt + BitVec.ofNat 64 (round8 (4 * n))).toNat),
    show (rt + BitVec.ofNat 64 (round8 (4 * n))).toNat - rt.toNat = round8 (4 * n) by omega]
  rw [show ∀ A B C D E F : SepProp, (A ∗ B ∗ C ∗ D) ∗ (E ∗ F) = ((A ∗ B ∗ C) ∗ E) ∗ (D ∗ F) from
    fun A B C D E F => by ac_rfl]
  exact entails_trans (sepConj_mono_left hA) (sepConj_mono_right hB)

/-- `alloc_words` with its pure fact as a subtype. -/
theorem alloc_sub (a : BitVec 64) (n : Nat) (hn : round8 (4 * n) ≤ 2 ^ 64) :
    memRegion a (round8 (4 * n)) = ∃∗ y : {ws : List (BitVec 32) // ws.length = n},
      (ConLecheX86.Prove.Store.pointsToWords32 a y.1 ∗
        memRegion (a + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n)) := by
  rw [alloc_words a n hn]; exact sepExists_pure_eq _ _

omit [XHost] in
theorem lw3_ne (lw : List (BitVec 64)) (x y z : BitVec 64) {j : Nat} (h5 : j ≠ 5) (h6 : j ≠ 6) (h7 : j ≠ 7) :
    (((lw.set 5 x).set 6 y).set 7 z).getD j 0#64 = lw.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h7), List.getElem?_set_ne (Ne.symm h6),
    List.getElem?_set_ne (Ne.symm h5)]

omit [XHost] in
theorem lw3_5 (lw : List (BitVec 64)) (x y z : BitVec 64) (hl : lw.length = 15) :
    (((lw.set 5 x).set 6 y).set 7 z).getD 5 0#64 = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by decide : (7 : Nat) ≠ 5),
    List.getElem?_set_ne (by decide : (6 : Nat) ≠ 5), List.getElem?_set_self (by omega : 5 < lw.length),
    Option.getD_some]

omit [XHost] in
theorem lw3_6 (lw : List (BitVec 64)) (x y z : BitVec 64) (hl : lw.length = 15) :
    (((lw.set 5 x).set 6 y).set 7 z).getD 6 0#64 = y := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by decide : (7 : Nat) ≠ 6),
    List.getElem?_set_self (by simp only [List.length_set]; omega : 6 < (lw.set 5 x).length), Option.getD_some]

omit [XHost] in
theorem lw3_7 (lw : List (BitVec 64)) (x y z : BitVec 64) (hl : lw.length = 15) :
    (((lw.set 5 x).set 6 y).set 7 z).getD 7 0#64 = z := by
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_set_self (by simp only [List.length_set]; omega : 7 < ((lw.set 5 x).set 6 y).length),
    Option.getD_some]

omit [XHost] in
theorem lw3_length (lw : List (BitVec 64)) (x y z : BitVec 64) :
    (((lw.set 5 x).set 6 y).set 7 z).length = lw.length := by
  simp only [List.length_set]

end Room

end ConLecheX86.F2.Prove.F11.G4.P0bRPv
