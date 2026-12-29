import ConLecheX86.F2.Prove.F9.TiersDE
import ConLecheX86.F2.Compose.SketchC

/-!
# The front's answer, cut to the first `n` records

`rg_cl_fold` lowers the number of records at `1200(%r14)` before it calls `cl_mark`, and `cl_mark` goes on into `cap_tiers`.
The release's contract of `cap_tiers` at this place is stated for the view that the front leaves, with all the records that
the front read. Here it is carried to the view with the lowered number.

`cutI I n` is the release's interface `I` with one thing changed: its `front` answers with the first `n` records. Neither the
layout nor any other part of the model is touched. The release's general theorem about the call (`tiersCDE`) holds for every
interface, so it holds for this one; what it asks for follows from what it asks for at `I` (`cutTiers_of`).
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.Top (TopModel FrontGhost FrontOutE)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutRE FrontOutT frontPure)
open ConLecheX86.F2.Entries (FrontOutRQ)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.F2.Prove.F9.ClCheckCap (TierI ArenaI TierLaw)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace Doppio.Par

/-- **The interface whose front answers with the first `n` records.** -/
def cutI (I : Iface) (n : Nat) : Iface :=
  { I with P := { I.P with front := fun b pb => match I.P.front b pb with
      | .ok q => .ok (q.1, q.2.take n)
      | .error e => .error e } }

section
variable {I : Iface} {n : Nat}

theorem cut_front {b pb : ByteArray} {σ : I.P.St} {rs : List I.P.Rec} (h : I.P.front b pb = .ok (σ, rs)) :
    (cutI I n).P.front b pb = .ok (σ, rs.take n) := by
  show (match I.P.front b pb with | .ok q => _ | .error e => _) = _
  rw [h]
  rfl

theorem cut_front_inv {b pb : ByteArray} {σ : I.P.St} {rs' : List I.P.Rec} (h : (cutI I n).P.front b pb = .ok (σ, rs')) :
    ∃ rs, I.P.front b pb = .ok (σ, rs) ∧ rs' = rs.take n := by
  change (match I.P.front b pb with | .ok q => Except.ok (q.1, q.2.take n) | .error e => .error e) = _ at h
  split at h
  · rename_i q hq
    cases h
    exact ⟨q.2, hq, rfl⟩
  · cases h

theorem cut_some {σ : I.P.St} (h : ∃ b pb rs, (cutI I n).P.front b pb = .ok (σ, rs)) : ∃ b pb rs, I.P.front b pb = .ok (σ, rs) := by
  obtain ⟨b, pb, rs, h⟩ := h
  obtain ⟨rs, h, -⟩ := cut_front_inv h
  exact ⟨b, pb, rs, h⟩

end

/-! ## The parts of the release's theorem, at the cut interface -/

section
variable {I : Iface} (n : Nat)

def cutTI (TI : TierI I) : TierI (cutI I n) where
  tw := TI.tw
  VT := TI.VT
  v_tier := TI.v_tier
  topOf := TI.topOf
  t_args := TI.t_args

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

def cutAI {TI : TierI I} {Xt : BitVec 64 → BitVec 64 → SepProp} {XtO : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp}
    (AI : ArenaI I TI Xt XtO) : ArenaI (cutI I n) (cutTI n TI) Xt XtO where
  us := AI.us
  n := AI.n
  Xr := AI.Xr
  Same := AI.Same
  same_live := AI.same_live
  v_in S B σ g h := AI.v_in S B σ g (cut_some h)
  v_back S B σ g wt h := AI.v_back S B σ g wt (cut_some h)

def cutTL {TI : TierI I} {tier : I.P.St → I.P.St} {Ok : I.P.St → Prop} {Lv : I.P.St → I.G → I.P.Rec → Prop}
    {XtO : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp} (TL : TierLaw I TI tier Ok Lv XtO) :
    TierLaw (cutI I n) (cutTI n TI) tier Ok Lv XtO where
  GtR := TL.GtR
  Fp := TL.Fp
  v_out S B σ g h := TL.v_out S B σ g (cut_some h)
  ok := TL.ok
  live S B σ g g' rs r hg h hr hm hl := by
    obtain ⟨b, pb, h⟩ := h
    obtain ⟨rs0, h0, rfl⟩ := cut_front_inv h
    exact TL.live S B σ g g' rs0 r hg ⟨b, pb, h0⟩ hr (List.mem_of_mem_take hm) hl
  own S B σ g g' rs r hg h hm hl ho := by
    obtain ⟨b, pb, h⟩ := h
    obtain ⟨rs0, h0, rfl⟩ := cut_front_inv h
    exact TL.own S B σ g g' rs0 r hg ⟨b, pb, h0⟩ (List.mem_of_mem_take hm) hl ho
  lo := TL.lo

end

/-! ## The view with the lowered number -/

section
variable [XHost]

/-- What the uncut view said of its witness, but for the stack's low end (which the cut view says again): it goes along with
the layout `g`, so that nothing of the front's answer is forgotten at the cut. -/
def FromFull (I : Iface) (E : I.G → Prop) (b pb : ByteArray) (S B : BitVec 64) (g : I.G) : Prop :=
  E g ∧ ∃ q : FrontGhost I, q.g0 = g ∧ I.P.front b pb = .ok (q.σ0, q.rs) ∧ DeclShape q.d ∧ q.os.length < 2 ^ 32 ∧ RecsV I q.d q.os q.rs q.σ0 ∧
    (∀ r ∈ q.rs, I.Live q.σ0 q.g0 r) ∧ AccD I S B q.d ∧ RdOK q.ob (4 * q.os.length)

/-- The view with the first `n` records, as the call of `cap_tiers` finds it behind the lowering. -/
def CutView (I : Iface) (E : I.G → Prop) (n : Nat) (b pb : ByteArray) (S B lo r : BitVec 64) : SepProp :=
  FrontOutRE (cutI I n) (FromFull I E b pb S B) b pb S B lo r

omit [XHost] in
theorem recsV_take {I : Iface} {d : ConLecheX86.Prove.F1.Decl.DeclImg} {os : List (BitVec 32)} {rs : List I.P.Rec} {σ : I.P.St} (h : RecsV I d os rs σ)
    (n : Nat) : RecsV I d (os.take n) (rs.take n) σ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr : ∀ i, i < (rs.take n).length → i < rs.length := fun i hi => by rw [List.length_take] at hi; lia
  have hg : ∀ i, i < (rs.take n).length → (os.take n).getD i 0#32 = os.getD i 0#32 := fun i hi => by
    rw [List.length_take] at hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by lia)]
  refine ⟨by rw [List.length_take, List.length_take, h1], fun i hi hk => ?_, fun i hi hk => ?_⟩
  · rw [hg i hi] at hk ⊢
    rw [List.getElem_take]
    exact h2 i (hr i hi) hk
  · rw [hg i hi] at hk ⊢
    rw [List.getElem_take]
    exact h3 i (hr i hi) hk

omit [XHost] in
theorem recsV_cut {I : Iface} {d : ConLecheX86.Prove.F1.Decl.DeclImg} {os : List (BitVec 32)} {rs : List I.P.Rec} {σ : I.P.St} {n : Nat} :
    RecsV (cutI I n) d os rs σ ↔ RecsV I d os rs σ := Iff.rfl

end

/-- **The call of `cap_tiers` at the cut view**: the release's fields `ctC` to `ct_post2` of `PartsF2`, with the first `n`
records. `cutTiers_of` makes it from what the release makes its own fields from. -/
structure CutTiers [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (n : Nat) where
  C : Type
  c : Contract C
  y : CallArgs → C
  F : CallArgs → SepProp
  meets : c.Meets 0 (Kraken.Labels.label! ConLecheX86.F2.Flush.Tiers.tiersLab)
  pre : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = P.B a → e.regs.rsp.toBitVec = P.top a - 8#64 →
    P.ElOK a → BootOK a → SliceOk a.work a.wlen →
    CutView (P.M a).I (P.E a) n a.b a.pb (Wof a) (P.B a) (P.lo a) (P.top a - 8#64) ∗ P.TierIn a ⊢ c.pre (y a) e ∗ F a
  args : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = P.B a → e.regs.rsp.toBitVec = P.top a - 8#64 →
    P.ElOK a → BootOK a → SliceOk a.work a.wlen → c.args (y a) e
  acc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = P.B a → e.regs.rsp.toBitVec = P.top a - 8#64 →
    P.ElOK a → BootOK a → SliceOk a.work a.wlen → WrOK (Wof a) (Lof a) → c.acc (y a) e
  ends : ∀ a (e : MachineData) a' s, c.ends (y a) e a' s → GiveUpAt e a' s
  post : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = P.B a → e.regs.rsp.toBitVec = P.top a - 8#64 →
    P.ElOK a → BootOK a → SliceOk a.work a.wlen → c.res (y a) e e' →
    c.post (y a) e e' ∗ F a ⊢ FrontOutT (cutI (P.M a).I n) (P.tier a) (P.TierOk a) (P.L a).LiveF
      (fun σ g => Cap16Fold.FoldStart (P.M a).I (P.L a) (Wof a) (P.B a) σ g)
      a.b a.pb (Wof a) (P.B a) (P.lo a) e ∗ anyHeap

/-- **A cut ghost comes from a full one**, with the same state and layout. -/
theorem cut_full [XHost] {I : Iface} {n : Nat} {E : I.G → Prop} {b pb : ByteArray} {S B lo : BitVec 64} {q : FrontGhost (cutI I n)}
    (hq : frontPure (cutI I n) b pb S B lo q) (he : FromFull I E b pb S B q.g0) :
    ∃ q0 : FrontGhost I, frontPure I b pb S B lo q0 ∧ E q0.g0 ∧ q0.σ0 = q.σ0 ∧ q0.g0 = q.g0 := by
  obtain ⟨h1, -, -, -, -, h6, -, -⟩ := hq
  obtain ⟨he, q0, hg, hf, r1, r2, r3, r4, r5, r6⟩ := he
  obtain ⟨rs, h1, -⟩ := cut_front_inv h1
  have e := hf.symm.trans h1
  refine ⟨q0, ⟨hf, r1, r2, r3, r4, by rw [hg]; exact h6, r5, r6⟩, by rw [hg]; exact he, ?_, hg⟩
  exact congrArg (fun z : Except _ _ => match z with | .ok q => q.1 | .error _ => q0.σ0) e

/-- **It holds where the release's own call holds.** The hypotheses are the release's (`ConLecheX86/F2/Compose/SupplyF2.lean`,
which makes `ct` and `ct_post2` from them), at the uncut interface. -/
noncomputable def cutTiers_of [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (n : Nat)
    (hct : ConLecheX86.F2.Flush.Tiers.CapTiersZMeets)
    (TI : ∀ a, TierI (P.M a).I) {Xt : ∀ _ : CallArgs, BitVec 64 → BitVec 64 → SepProp}
    {XtO : ∀ a : CallArgs, BitVec 64 → BitVec 64 → (P.M a).I.P.St → (P.M a).I.G → SepProp} (AI : ∀ a, ArenaI (P.M a).I (TI a) (Xt a) (XtO a))
    (hTin : ∀ a, P.TierIn a = Xt a (Wof a) (P.B a))
    (hE : ∀ a σ g g1 rs, (P.M a).I.P.front a.b a.pb = .ok (σ, rs) → (AI a).Same σ g g1 → P.E a g → P.E a g1)
    (hAcc : ∀ a, P.ElOK a → WrOK (Wof a) (Lof a) → WrOK (P.B a) (4 * (AI a).n))
    (hBlk : ∀ a, P.ElOK a → 4096 ≤ Lof a)
    (TL : ∀ a, TierLaw (P.M a).I (TI a) (P.tier a) (P.TierOk a) (P.L a).LiveF (XtO a))
    (hT : ∀ (a : CallArgs) (q : FrontGhost (P.M a).I), frontPure (P.M a).I a.b a.pb (Wof a) (P.B a) (P.lo a) q → P.E a q.g0 →
      ∀ g', (TL a).GtR (Wof a) (P.B a) q.σ0 q.g0 g' →
      (P.M a).I.V (Wof a) (P.B a) (P.tier a q.σ0) g' ⊢
        ⌜Cap16Fold.FoldStart (P.M a).I (P.L a) (Wof a) (P.B a) (P.tier a q.σ0) g'⌝ ∗ (P.M a).I.V (Wof a) (P.B a) (P.tier a q.σ0) g')
    (hFp : ∀ (a : CallArgs) (q : FrontGhost (P.M a).I), frontPure (P.M a).I a.b a.pb (Wof a) (P.B a) (P.lo a) q → P.E a q.g0 → (TL a).Fp q.σ0 q.g0) :
    CutTiers P n :=
  let M' : CallArgs → TopModel := fun a => ⟨cutI (P.M a).I n⟩
  let E' : ∀ a, (M' a).I.G → Prop := fun a => FromFull (P.M a).I (P.E a) a.b a.pb (Wof a) (P.B a)
  have full : ∀ (a : CallArgs) (q : FrontGhost (M' a).I), frontPure (M' a).I a.b a.pb (Wof a) (P.B a) (P.lo a) q → E' a q.g0 →
      ∃ q0 : FrontGhost (P.M a).I, frontPure (P.M a).I a.b a.pb (Wof a) (P.B a) (P.lo a) q0 ∧ P.E a q0.g0 ∧ q0.σ0 = q.σ0 ∧ q0.g0 = q.g0 :=
    fun _ _ => cut_full
  { C := CallArgs
    c := ConLecheX86.F2.Prove.F9.ClCheckCap.tiersCDE M' (fun a => cutTI n (TI a)) (fun a => cutAI n (AI a)) P.B P.lo E'
    y := id
    F := fun _ => emp
    meets := ConLecheX86.F2.Prove.F9.ClCheckCap.tiersCDE_meets M' _ _ P.B P.lo E' hct
    pre := fun a e h14 h15 hsp _ _ _ => by
      rw [hTin]
      refine entails_trans (sepConj_mono_left ?_) (ConLecheX86.F2.Prove.F9.ClCheckCap.tiersDE_pre M' (fun a => cutTI n (TI a)) (fun a => cutAI n (AI a)) P.B P.lo E' a e h14 h15)
      rw [ConLecheX86.Prove.F9.ClCheckCap.frontOutE_eq, hsp]
      exact entails_refl _
    args := fun a e _ _ _ _ _ _ => ConLecheX86.F2.Prove.F9.ClCheckCap.tiersDE_args M' _ _ P.B P.lo E' a e
    acc := fun a e h14 h15 _ hel _ _ hW => ConLecheX86.F2.Prove.F9.ClCheckCap.tiersDE_acc M' _ _ P.B P.lo E' a e h14 h15
      (hW.within (by rw [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; exact hBlk a hel)) (hAcc a hel hW)
    ends := fun a e a' s h => ConLecheX86.F2.Prove.F9.ClCheckCap.tiersDE_ends M' _ _ P.B P.lo E' a e a' s h
    post := fun a e e' h14 h15 _ _ _ _ _ =>
      ConLecheX86.F2.Prove.F9.ClCheckCap.tiersDE_post M' (fun a => cutTI n (TI a)) (fun a => cutAI n (AI a)) P.B P.lo E' P.tier P.TierOk (fun a => (P.L a).LiveF) (fun a => cutTL n (TL a))
        (fun a σ g => Cap16Fold.FoldStart (P.M a).I (P.L a) (Wof a) (P.B a) σ g) a
        (by
          rintro σ g g1 rs hf hs ⟨he, q, rfl, hq, r1, r2, r3, r4, r5, r6⟩
          obtain ⟨rs0, hf, -⟩ := cut_front_inv hf
          have e : q.σ0 = σ := congrArg (fun z : Except _ _ => match z with | .ok q => q.1 | .error _ => q.σ0) (hq.symm.trans hf)
          subst e
          exact ⟨hE a _ _ _ _ hf hs he, { q with g0 := g1 }, rfl, hq, r1, r2, r3, fun r hr => (AI a).same_live hs (r4 r hr), r5, r6⟩)
        (by
          intro q hq he g' hg
          obtain ⟨q0, h1, h2, h3, h4⟩ := full a q hq he
          have := hT a q0 h1 h2 g' (by rw [h3, h4]; exact hg)
          rw [h3] at this
          exact this)
        (by
          intro q hq he
          obtain ⟨q0, h1, h2, h3, h4⟩ := full a q hq he
          have := hFp a q0 h1 h2
          rw [h3, h4] at this
          exact this) e e' h14 h15 }

/-- **What the cut call may write is what the uncut call may write**: its access facts follow from those of the release's own call, at
every host. This matters where the host is narrow, and the access facts speak of the one place that the call writes. -/
theorem cut_acc [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] (M : CallArgs → TopModel) (n : Nat) (TI : ∀ a, TierI (M a).I) {Xt : ∀ _ : CallArgs, BitVec 64 → BitVec 64 → SepProp}
    {XtO : ∀ a : CallArgs, BitVec 64 → BitVec 64 → (M a).I.P.St → (M a).I.G → SepProp} (AI : ∀ a, ArenaI (M a).I (TI a) (Xt a) (XtO a)) (B lo : CallArgs → BitVec 64)
    (E : ∀ a, (M a).I.G → Prop) {a : CallArgs} {e : MachineData} (h : (ConLecheX86.F2.Prove.F9.ClCheckCap.tiersCDE M TI AI B lo E).acc a e) :
    (ConLecheX86.F2.Prove.F9.ClCheckCap.tiersCDE (fun a => ⟨cutI (M a).I n⟩) (fun a => cutTI n (TI a)) (fun a => cutAI n (AI a)) B lo
      (fun a => FromFull (M a).I (E a) a.b a.pb (Wof a) (B a))).acc a e := by
  rintro ⟨q, r⟩ ⟨⟨hq, he⟩, h2, h3, h4⟩
  obtain ⟨q0, k1, k2, k3, k4⟩ := cut_full hq he
  have H := h (q0, r)
  dsimp only at H h2 h3 h4 ⊢
  rw [k3, k4] at H
  exact H ⟨⟨k1, k4 ▸ k2⟩, h2, h3, h4⟩

end Doppio.Par

#print axioms Doppio.Par.cutTiers_of
#print axioms Doppio.Par.cut_acc
