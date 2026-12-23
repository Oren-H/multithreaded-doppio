import ConLecheX86.Prove.F9.ClCheckCap
import ConLecheX86.Prove.Cap.TiersSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open Std.ExtHashMap (sep_mono)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Top (FrontGhost FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F0.Layout (cellsAt)
open ConLecheX86.Prove.Cap (Args reads inWords outWords capTiersC CapTiersMeets outWords_full)

namespace ConLecheX86.Prove.F9.ClCheckCap

/-! ## 1. A contract whose ghost the entry memory holds -/

section ExG

variable {α β γ : Type}

/-- **`c` with its ghost held by the pre**: at the ghost `y`, the pre is `c`'s pre at `f y w` for some witness
`w` with `Φ y w` and `c`'s `args`, beside a rest `G y w t`; the post is `c`'s post at the same `w` with `c`'s
`res`, beside the same rest; the ends are `c`'s at some `w`; the access facts are `c`'s at every `w`. -/
def exG (c : Contract α) (f : γ → β → α) (Φ : γ → β → Prop) (G : γ → β → MachineData → SepProp) :
    Contract γ where
  pre y t := ∃∗ w : β, ⌜Φ y w ∧ c.args (f y w) t⌝ ∗ (c.pre (f y w) t ∗ G y w t)
  post y t s := ∃∗ w : β, ⌜Φ y w ∧ c.res (f y w) t s⌝ ∗ (c.post (f y w) t s ∗ G y w t)
  ends y t a s := ∃ w, Φ y w ∧ c.ends (f y w) t a s
  acc y t := ∀ w, Φ y w → c.acc (f y w) t

/-- **A contract met is met with its ghost held by the pre**: the witness is read off the entry memory and the
rest `G` rides in the frame. -/
theorem exG_meets [XHost] {c : Contract α} {d : Nat} {entry : Int64} (h : c.Meets d entry)
    (f : γ → β → α) (Φ : γ → β → Prop) (G : γ → β → MachineData → SepProp) :
    (exG c f Φ G).Meets d entry := by
  intro y R ra t hcall _ hacc hstk
  obtain ⟨hal, hdf, a1, b1, hu1, hd1, hA, a2, b2, hu2, hd2, hB, hh, hhold, hmatch⟩ := hcall
  have hhold' : (∃∗ w : β, (⌜Φ y w ∧ c.args (f y w) t.noMem⌝ ∗
      (c.pre (f y w) t.noMem ∗ G y w t.noMem)) ∗ R).holds hh := by
    rw [← sepExists_sepConj]; exact hhold
  obtain ⟨w, hw0⟩ := hhold'
  have hw : ((⌜Φ y w ∧ c.args (f y w) t.noMem⌝ ∗ (c.pre (f y w) t.noMem ∗ G y w t.noMem)) ∗ R).holds hh :=
    hw0
  rw [sepConj_assoc, pure_sepConj] at hw
  obtain ⟨⟨hΦ, hargs⟩, hw⟩ := hw
  rw [sepConj_assoc] at hw
  refine h.use (x := f y w) (R := G y w t.noMem ∗ R)
    ⟨hal, hdf, a1, b1, hu1, hd1, hA, a2, b2, hu2, hd2, hB, hh, hw, hmatch⟩ hargs (hacc w hΦ) hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, trivial⟩
    rw [← sepConj_assoc]
    refine sepConj_mono_left ?_
    exact entails_trans (pure_intro (φ := Φ y w ∧ c.res (f y w) t.noMem st.data.noMem) ⟨hΦ, hr⟩)
      (sepExists_intro (P := fun w => ⌜Φ y w ∧ c.res (f y w) t.noMem st.data.noMem⌝ ∗
        (c.post (f y w) t.noMem st.data.noMem ∗ G y w t.noMem)) w)
  · refine Or.inr ⟨⟨w, hΦ, he⟩, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

end ExG

/-! ## 2. The eight words in the view -/

structure TierI (I : Iface) where
  /-- The eight words' values: `S_SMALL`, `S_ARENA_TOP`, `S_ARENA_END` and the five others. -/
  tw : BitVec 64 → BitVec 64 → I.P.St → I.G → Args
  /-- The view without the eight words. -/
  VT : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp
  /-- The view holds the eight words. -/
  v_tier : ∀ S B σ g, I.V S B σ g = ((reads S (tw S B σ g) ∗ cellsAt S (inWords (tw S B σ g))) ∗ VT S B σ g)
  /-- The view's cells give `capTiersC`'s bounds (the store's top is at most its cap, the arena's words at most
  `C_ARENA_WORDS`). -/
  t_args : ∀ S B σ g, I.V S B σ g ⊢
    ⌜(tw S B σ g).small < 2 ^ 64 ∧ (tw S B σ g).P ≤ (tw S B σ g).A ∧
      (tw S B σ g).A ≤ ConLecheX86.Model.Layout.C_ARENA_WORDS⌝ ∗ I.V S B σ g

variable [XHost] (I : Iface) (TI : TierI I) (Bf lof : CallArgs → BitVec 64)

/-- `FrontOut`'s pure part at the witness `q`. -/
def frontPure (b pb : ByteArray) (S B lo : BitVec 64) (q : FrontGhost I) : Prop :=
  I.P.front b pb = .ok (q.σ0, q.rs) ∧ DeclShape q.d ∧ q.os.length < 2 ^ 32 ∧ RecsV I q.d q.os q.rs ∧
    (∀ r ∈ q.rs, I.Live q.σ0 r) ∧ I.LoOK q.g0 lo ∧ AccD I S B q.d ∧ RdOK q.ob (4 * q.os.length)

/-- `FrontOut`'s cells at the witness `q` without the eight words. -/
def frontRest (S B lo : BitVec 64) (q : FrontGhost I) (t : MachineData) : SepProp :=
  ((DeclCells S q.d ∗ TI.VT S B q.σ0 q.g0) ∗ OrderCells S q.ob q.os) ∗ StackCells lo t

/-- **`cap_tiers` at the capped `cl_check`'s call** (the contract `ctC` of `PartsC`): `capTiersC` with its ghost
read off `FrontOut`'s witness. -/
def tiersC : Contract CallArgs :=
  exG capTiersC (fun a (q : FrontGhost I) => TI.tw (Wof a) (Bf a) q.σ0 q.g0)
    (fun a q => frontPure I a.b a.pb (Wof a) (Bf a) (lof a) q)
    (fun a q t => frontRest I TI (Wof a) (Bf a) (lof a) q t)

/-- The field `ct_pre` of `PartsC` (with `TierIn a = emp`, `CtF a = emp`, `ctx a = a`). -/
theorem tiers_pre (a : CallArgs) (e : MachineData) (hS : e.regs.r14.toBitVec = Wof a) :
    FrontOut I a.b a.pb (Wof a) (Bf a) (lof a) e ∗ emp ⊢ (tiersC I TI Bf lof).pre a e ∗ emp := by
  simp only [sepConj_emp, tiersC, exG]
  unfold FrontOut
  refine sepExists_elim (fun q => pure_elim (fun hq => ?_))
  simp only [Cells]
  refine entails_trans (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right (TI.t_args _ _ _ _)))) ?_
  rw [sepConj_pure_left_comm, sepConj_assoc, sepConj_assoc]
  refine pure_elim (fun hx => ?_)
  refine entails_trans ?_ (sepExists_intro q)
  refine Entails.pure_right ⟨hq, hx⟩ ?_
  simp only [capTiersC, hS]
  rw [TI.v_tier]
  unfold frontRest
  exact Entails.of_eq (by ac_rfl)

/-- The field `ct_args` of `PartsC`. -/
theorem tiers_args (a : CallArgs) (e : MachineData) : (tiersC I TI Bf lof).args a e := trivial

/-- The field `ct_acc` of `PartsC`: the state block is writable. -/
theorem tiers_acc (a : CallArgs) (e : MachineData) (hS : e.regs.r14.toBitVec = Wof a)
    (hW : WrOK (Wof a) 4096) : (tiersC I TI Bf lof).acc a e := by
  intro _ _
  show WrOK e.regs.r14.toBitVec ConLecheX86.Model.Layout.S_SIZE
  rw [hS]; exact hW

/-- The field `ct_ends` of `PartsC`: the jump to `cl_exhausted` is a give-up. -/
theorem tiers_ends (a : CallArgs) (e : MachineData) (a' : Int64) (s : MachineData)
    (h : (tiersC I TI Bf lof).ends a e a' s) : ConLecheX86.Prove.Exit.GiveUpAt e a' s := by
  obtain ⟨_, _, hg, _⟩ := h
  exact hg


end ConLecheX86.Prove.F9.ClCheckCap
