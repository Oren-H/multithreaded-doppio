import ConLecheX86.F2.Prove.F9.DeclTbl30C16R
import DoppioParModel.Range

/-!
# The counter of a range, in the interface of the declaration level

`checker/par/asm/rg_decl_kind.s` counts down the word at 2560 of the state block: while it is not 0, a record is written down
and not checked. The release proves `rg_decl_step` and `rg_drv_fold` over an abstract interface (`Iface`), for every model and
every view. Neither text changes in `doppio-par`, so their theorems are used here at a new interface, `cntI I rec`:

* its state is the state of `I` and the counter;
* its view is the view of `I` and the cell of the counter;
* its check by kind is `rec` while the counter is not 0, and the one of `I` from then on.

`rangeStep_of_cnt` says that a step at this interface is `rangeStep`, the step of a worker, and `rangeFold_of_cnt` that a
fold is `RangeFold`, with the counter as the number of records that are still before the range.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Parts WM declStep declStep_inv declStep_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.Flush (FlushI LArgs)

namespace Doppio.Par

/-! ## The model with a counter -/

/-- What `rg_decl_kind` leaves in the counter. -/
def cntDec (c : BitVec 64) : BitVec 64 := if c = 0#64 then 0#64 else c - 1#64

/-- A step on the state, with a new value of the counter. -/
def withCnt {St : Type} (m : WM St Unit) (c' : BitVec 64) : WM (St × BitVec 64) Unit := fun s =>
  match m s.1 with
  | .ok (u, σ') => .ok (u, (σ', c'))
  | .error e => .error e

theorem withCnt_ok {St : Type} {m : WM St Unit} {c' : BitVec 64} {s s' : St × BitVec 64} :
    withCnt m c' s = .ok ((), s') ↔ m s.1 = .ok ((), s'.1) ∧ s'.2 = c' := by
  unfold withCnt
  constructor
  · intro h
    split at h
    · next u σ' hm =>
      injection h with h
      injection h with _ h
      subst h
      exact ⟨hm, rfl⟩
    · exact nomatch h
  · rintro ⟨h, rfl⟩
    rw [h]

/-- **The parts of the model with the counter**: `rec` for the check by kind while the counter is not 0. -/
def cntP (P : Parts) (rec : P.Rec → WM P.St Unit) : Parts where
  St := P.St × BitVec 64
  Rec := P.Rec
  front b p := match P.front b p with
    | .ok (σ, rs) => .ok ((σ, 0#64), rs)
    | .error e => .error e
  basisOk s r := P.basisOk s.1 r
  gateBefore r s := withCnt (P.gateBefore r) s.2 s
  kind r s := withCnt (if s.2 = 0#64 then P.kind r else rec r) (cntDec s.2) s
  gateAfter s r := P.gateAfter s.1 r
  factsOk s s' r := P.factsOk s.1 s'.1 r

theorem cntP_kind {P : Parts} {rec : P.Rec → WM P.St Unit} {r : P.Rec} {s s' : P.St × BitVec 64} :
    (cntP P rec).kind r s = .ok ((), s') ↔
      (if s.2 = 0#64 then P.kind r else rec r) s.1 = .ok ((), s'.1) ∧ s'.2 = cntDec s.2 := withCnt_ok

/-- **A step with the counter is a step of a worker.** -/
theorem rangeStep_of_cnt {P : Parts} {rec : P.Rec → WM P.St Unit} {r : P.Rec} {s s' : P.St × BitVec 64}
    (h : declStep (cntP P rec) r s = .ok ((), s')) :
    rangeStep P rec (s.2 ≠ 0#64) r s.1 = .ok ((), s'.1) ∧ s'.2 = cntDec s.2 := by
  obtain ⟨s1, hg, hk, ha, hb, hf⟩ := declStep_inv h
  obtain ⟨hg1, hg2⟩ := withCnt_ok.mp hg
  obtain ⟨hk1, hk2⟩ := cntP_kind.mp hk
  rw [hg2] at hk1 hk2
  refine ⟨?_, hk2⟩
  by_cases hc : s.2 = 0#64
  · rw [ite_eq_left hc] at hk1
    rw [rangeStep, ite_eq_right (not_not_intro hc)]
    exact declStep_of hg1 hk1 ha hb hf
  · rw [ite_eq_right hc] at hk1
    rw [rangeStep, ite_eq_left hc]
    exact declStep_of (P := withKind P rec) hg1 hk1 ha hb hf

/-- `rangeStep` reads the truth of `before` and not how it is decided. -/
theorem rangeStep_iff {P : Parts} {rec : P.Rec → WM P.St Unit} {a b : Prop} [Decidable a] [Decidable b] (h : a ↔ b)
    (r : P.Rec) (σ : P.St) : rangeStep P rec a r σ = rangeStep P rec b r σ := by
  unfold rangeStep
  by_cases ha : a
  · rw [ite_eq_left ha, ite_eq_left (h.mp ha)]
  · rw [ite_eq_right ha, ite_eq_right (fun hb => ha (h.mpr hb))]

/-! ## The interface with the counter -/

/-- The cell of the counter. -/
def CntCell (S : BitVec 64) (c : BitVec 64) : SepProp := (S + 2560#64) ↦₆₄ c

/-- What the interface asks of `rec`, as it asks it of the check by kind (`Iface.basis_stable`). -/
def BasisStable (I : Iface) (rec : I.P.Rec → WM I.P.St Unit) : Prop :=
  ∀ σ g σ' g' r, I.Live σ g r → I.Grows σ g σ' g' → rec r σ = .ok ((), σ') →
    I.P.basisOk σ' r = some true → I.P.basisOk σ r = some true

/-- `I` with `rec` for the check by kind. -/
def recI (I : Iface) (rec : I.P.Rec → WM I.P.St Unit) (hb : BasisStable I rec) : Iface :=
  { I with P := withKind I.P rec, basis_stable := hb }

/-- **`I` with the counter.** -/
def cntI (I : Iface) (rec : I.P.Rec → WM I.P.St Unit) (hb : BasisStable I rec) : Iface where
  P := cntP I.P rec
  G := I.G
  V S B s g := I.V S B s.1 g ∗ CntCell S s.2
  top := I.top
  VR S B s g := I.VR S B s.1 g ∗ CntCell S s.2
  v_top S B s g := by rw [I.v_top, sepConj_assoc]
  DeclAt := I.DeclAt
  tagOf := I.tagOf
  tag_byte := I.tag_byte
  Acc := I.Acc
  Live s := I.Live s.1
  Grows s g s' g' := I.Grows s.1 g s'.1 g'
  live_kind s g s' g' := I.live_kind s.1 g s'.1 g'
  basis_stable s g s' g' r hl hg hk h := by
    obtain ⟨hk1, -⟩ := cntP_kind.mp hk
    by_cases hc : s.2 = 0#64
    · rw [ite_eq_left hc] at hk1; exact I.basis_stable s.1 g s'.1 g' r hl hg hk1 h
    · rw [ite_eq_right hc] at hk1; exact hb s.1 g s'.1 g' r hl hg hk1 h
  cur s := I.cur s.1
  CurOK s := I.CurOK s.1
  cur_lt s := I.cur_lt s.1
  cur_grows s g s' g' := I.cur_grows s.1 g s'.1 g'
  cur_gate r s s' h := I.cur_gate r s.1 s'.1 (withCnt_ok.mp h).1
  LoOK := I.LoOK
  lo_grows s g s' g' := I.lo_grows s.1 g s'.1 g'
  Inv s := I.Inv s.1
  inv_of S B s g m F h := I.inv_of S B s.1 g m (CntCell S s.2 ∗ F) (by rw [← sepConj_assoc]; exact h)
  Own s := I.Own s.1
  own_grows s g s' g' := I.own_grows s.1 g s'.1 g'

section
variable (I : Iface) (rec : I.P.Rec → WM I.P.St Unit) (hb : BasisStable I rec)

/-- The cells with the counter are the cells and the counter. -/
theorem cells_cnt (S B : BitVec 64) (d : DeclImg) (s : I.P.St × BitVec 64) (g : I.G) :
    Cells (cntI I rec hb) S B d s g = Cells I S B d s.1 g ∗ CntCell S s.2 := by
  show DeclCells S d ∗ (I.V S B s.1 g ∗ CntCell S s.2) = (DeclCells S d ∗ I.V S B s.1 g) ∗ CntCell S s.2
  rw [sepConj_assoc]

/-! ## The fold -/

omit hb in
/-- One step of the fold: the counter goes on with the number of records. -/
theorem cnt_next {lo : Nat} (hlo : lo < 2 ^ 64) {n : Nat} {r : I.P.Rec} {s s' : I.P.St × BitVec 64}
    (hc : s.2 = BitVec.ofNat 64 (lo - n)) (hs : declStep (cntP I.P rec) r s = .ok ((), s')) :
    rangeStep I.P rec (n < lo) r s.1 = .ok ((), s'.1) ∧ s'.2 = BitVec.ofNat 64 (lo - (n + 1)) := by
  obtain ⟨hr, hc'⟩ := rangeStep_of_cnt hs
  have hz : s.2 = 0#64 ↔ ¬ n < lo := by
    rw [hc]
    constructor
    · intro h
      have h := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at h
      omega
    · intro h; rw [show lo - n = 0 by omega]
  refine ⟨(rangeStep_iff (show s.2 ≠ 0#64 ↔ n < lo by rw [Ne, hz, Decidable.not_not]) r s.1).symm.trans hr, ?_⟩
  rw [hc', cntDec]
  by_cases h0 : s.2 = 0#64
  · rw [ite_eq_left h0]
    have := hz.mp h0
    rw [show lo - (n + 1) = 0 by omega]
  · rw [ite_eq_right h0]
    have := Decidable.not_not.mp (fun h => h0 (hz.mpr h))
    rw [hc]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-- **A fold with the counter, from `c0`, is the fold of a worker whose range starts at `c0`**: the counter is `c0` less
the number of records done. -/
theorem rangeFold_of_cnt {Fl : I.P.St → I.G → I.P.St → I.G → Prop} {c0 : BitVec 64} {σ0 : I.P.St} {g0 g : I.G}
    {rs : List I.P.Rec} {s : I.P.St × BitVec 64}
    (h : Cap16Fold.FoldF (cntI I rec hb) (fun (s : I.P.St × BitVec 64) (g : I.G) (s' : I.P.St × BitVec 64) (g' : I.G) =>
      Fl s.1 g s'.1 g' ∧ s'.2 = s.2) (σ0, c0) g0 rs s g) :
    RangeFold I.P rec I.Grows Fl c0.toNat σ0 g0 rs s.1 g ∧ s.2 = BitVec.ofNat 64 (c0.toNat - rs.length) := by
  refine Cap16Fold.FoldF.rec (I := cntI I rec hb)
    (motive := fun (rs : List I.P.Rec) (s : I.P.St × BitVec 64) (g : I.G) _ =>
      RangeFold I.P rec I.Grows Fl c0.toNat σ0 g0 rs s.1 g ∧
        s.2 = BitVec.ofNat 64 (c0.toNat - @List.length I.P.Rec rs)) ?_ ?_ ?_ h
  · refine ⟨.nil, ?_⟩
    show c0 = BitVec.ofNat 64 (c0.toNat - 0)
    rw [Nat.sub_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · intro (rs : List I.P.Rec) (s : I.P.St × BitVec 64) (s' : I.P.St × BitVec 64) (g : I.G) (g' : I.G)
      (r : I.P.Rec) _ hs hg ⟨ih, hc⟩
    obtain ⟨hrs, hc'⟩ := cnt_next I rec c0.isLt hc hs
    refine ⟨.step (P := I.P) r ih hrs hg, hc'.trans ?_⟩
    exact congrArg (fun n => BitVec.ofNat 64 (c0.toNat - n)) (@List.length_append I.P.Rec rs [r]).symm
  · intro rs s s' g g' _ hf ⟨ih, hc⟩
    exact ⟨.flush ih hf.1, hf.2.trans hc⟩

end

end Doppio.Par
