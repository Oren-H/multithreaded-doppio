import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.Prove.F7.ProjLit
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.Prove.F7.SlcLink
import ConLecheX86.Prove.F5.Spine
import X86WP.Heap.Field
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.WmIota

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

section Model

variable (fe : EnvV) (eg : Bool) (k : KnotH) (d : Nat) (c : Handle) (isK : Bool) (rules : List RecRuleH)

end Model

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- Any assertion beside the frame weakens to `anyHeap`. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- One 8-byte cell off the bottom of a region below `r`. -/
theorem step8 (r : BitVec 64) (c : Nat) (hc : 8 ≤ c) (hc2 : c < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 c) c =
      memRegion (r - BitVec.ofNat 64 c) 8 ∗ memRegion (r - BitVec.ofNat 64 (c - 8)) (c - 8) := by
  have h := memRegion_split (r - BitVec.ofNat 64 c) 8 (c - 8) (by lia)
  rw [show 8 + (c - 8) = c by lia] at h
  rw [h]
  congr 2
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-- **The stack area at the frame** of four pushed words and 40 bytes (`[r - 72, r)`, `r` the entry's `rsp`). -/
theorem frame9 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗
      (memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
          (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 72#64).toNat - lo.toNat))))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 72) h]
  rw [step8 r 72 (by decide) (by decide), step8 r 64 (by decide) (by decide), step8 r 56 (by decide) (by decide),
    step8 r 48 (by decide) (by decide), step8 r 40 (by decide) (by decide), step8 r 32 (by decide) (by decide),
    step8 r 24 (by decide) (by decide), step8 r 16 (by decide) (by decide)]
  have e : r.toNat - 72 - lo.toNat = (r - 72#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]
  simp only [sepConj_assoc]

theorem t_of_s {s t : BitVec 64} (h : s = t - 72#64) : t = s + 72#64 := by
  rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem sub72_toNat {r : BitVec 64} (h : 72 ≤ r.toNat) : (r - 72#64).toNat = r.toNat - 72 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

/-- The arguments of a callee: the caller's `S`, `B`, `fe`, tower, stack area; a new image, state, fuel, own part. -/
def re {V : KView} {α β : Type} (x : KArgs V α) (xi : KImg V) (σ : RState) (φ : Nat) (a : β) : KArgs V β :=
  { S := x.S, B := x.B, fe := x.fe, x := xi, σ := σ, φ := φ, e := x.e, lo := x.lo, lim := x.lim, a := a }

theorem isName_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hn : IotaB.IsName st h) :
    IotaB.IsName st' h := by
  obtain ⟨v, hv⟩ := hn
  exact ⟨v, hx.node? hv⟩

theorem live_of_decodeE {st : Store} {h : Handle} {e} (hd : st.decodeE h = some e) : LiveE st h := by
  unfold LiveE
  cases hv : st.viewE? h with
  | none => rw [ConLecheX86.Model.Store.decodeE.eq_def, hv] at hd; exact absurd hd (by simp)
  | some _ => rfl

theorem const_ls {st : Store} (hwf : st.WF) {h cn us : Handle} (hv : st.viewE? h = some (.const cn us)) :
    ∃ l, st.viewLs? us = some l := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  have hd := ConLecheX86.Link.decodeE_of_view hwf hv
  dsimp only at hd
  rw [hd] at hs
  cases hl : st.decodeLs us with
  | none => rw [hl] at hs; simp [opt2] at hs
  | some _ =>
    obtain ⟨l, hl', -⟩ := ConLecheX86.Link.decodeLs_inv hl
    exact ⟨l, hl'⟩

/-- The low byte of unit `h` of a live expression node is its tag. -/
theorem tag8u {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 8 (img.us.getD h 0#32) = BitVec.ofNat 8 (tagOf (.e e)) := by
  have ht := (ConLecheX86.Prove.Store.live_facts2 hok hv).1
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  apply BitVec.eq_of_toNat_eq
  have h1 := ConLecheX86.Prove.Store.tag32u img.us h
  rw [ht, BitVec.toNat_setWidth] at h1
  have h8 := (BitVec.setWidth 8 (img.us.getD h 0#32)).isLt
  rw [BitVec.toNat_ofNat]
  lia

/-- A level list node: its units end inside the arena, its length is below `2 ^ 32` and sits in unit `h + 2`. -/
theorem ls_facts2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {l : List Handle}
    (hl : st.viewLs? h = some l) :
    h + 4 ≤ img.us.length ∧ l.length < 2 ^ 32 ∧ img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 l.length := by
  have hn := ConLecheX86.Link.node?_of_viewLs hl
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hs := hok.wf2.span h ent he
  have hs2 : (h : Nat) + ent.node.units ≤ st.top := hs.2
  have h2 : 2 ≤ ent.node.words := by rw [hnode]; simp only [Node.words]; lia
  have hu : ent.node.units = 2 * ent.node.words := by rw [hnode]; rfl
  have h3 := hok.wf2.top_le
  have h4 := hok.arena.len
  have hf := hok.wf2.fits h ent he
  rw [hnode] at hf
  have hL : l.length < 2 ^ 32 := by simpa [Node.fits] using hf
  have hF := (hok.arena.node h ent he).2
  rw [hnode] at hF
  have hlo := ConLecheX86.Prove.Store.u64At_low img.us (h + 2)
  rw [hF.1, BitVec.toNat_ofNat] at hlo
  refine ⟨by lia, hL, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [show (0#32 : BitVec 32) = 0 from rfl, ← hlo, BitVec.toNat_ofNat]
  lia

/-- An application's function: unit `h + 1`. -/
theorem app_unit1 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h f a : Handle}
    (hv : st.viewE? h = some (.app f a)) : img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 f :=
  (ConLecheX86.Prove.Store.live_facts2 hok hv).2.1.1

/-- A constant's name and level list: units `h + 2` and `h + 3`. -/
theorem const_units {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h cn us : Handle}
    (hv : st.viewE? h = some (.const cn us)) (hcn : cn < 2 ^ 32) (hus : us < 2 ^ 32) :
    img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 cn ∧ img.us.getD (h + 3) 0#32 = BitVec.ofNat 32 us :=
  ConLecheX86.Prove.Store.u64At_pack (live_facts2 hok hv).2.1 hcn hus

theorem app_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : BitVec.setWidth 8 (img.us.getD h 0#32) = 5#8) :
    ∃ f a, e = .app f a := by
  rw [tag8u hok hv] at ht
  cases e <;> simp [tagOf] at ht ⊢

theorem not_app_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : (BitVec.setWidth 8 (img.us.getD h 0#32) == 5#8) = false) :
    ∀ f a, e ≠ .app f a := by
  rw [tag8u hok hv] at ht
  intro f a he
  subst he
  simp [tagOf] at ht

theorem const_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : BitVec.setWidth 8 (img.us.getD h 0#32) = 4#8) :
    ∃ c us, e = .const c us := by
  rw [tag8u hok hv] at ht
  cases e <;> simp [tagOf] at ht ⊢

theorem not_const_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : (BitVec.setWidth 8 (img.us.getD h 0#32) == 4#8) = false) :
    ∀ c us, e ≠ .const c us := by
  rw [tag8u hok hv] at ht
  intro c us he
  subst he
  simp [tagOf] at ht

/-- Slot 5 of the H area (`8212(%r14)`) is readable. -/
theorem rd_h5 [XHost] {r : BitVec 64} {L : Nat} (h : RdOK (r + 8192#64) (4 * L)) (hL : L = 4096) :
    RdOK (r + 8212#64) 4 := by
  refine RdOK.within h ?_
  rw [hL, show r + 8212#64 - (r + 8192#64) = 20#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  decide

/-- A unit read zero-extended into a 64-bit register: its number. -/
theorem unit_val' {u : BitVec 32} {a : Nat} (hf : u = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 u).toNat = a := by
  rw [BitVec.toNat_setWidth, hf, BitVec.toNat_ofNat]
  lia

/-- `cmpl 8212(%r14), %edx` on a constant's name unit: the name handle against H slot 5. -/
theorem name_cmp {cn : Nat} {u h5 : BitVec 32} (hw : u = BitVec.ofNat 32 cn) (hc : cn < 2 ^ 32) :
    u = h5 ↔ cn = h5.toNat := by
  subst hw
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    lia
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    lia

/-- **The spine's length and its arguments**: where `numArgsS` counts, `appArgsAccS` collects, and the count is
the list's length (both recursions walk the same `app` chain). -/
theorem numArgs_appArgs {st : Store} :
    ∀ {h : Handle} {m n : Nat} {acc : List Handle}, Red.numArgsS st h n = some m →
      ∃ L, Red.appArgsAccS st h acc = some L ∧ L.length + n = m + acc.length := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro m n acc hr
    rw [Red.numArgsS] at hr
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr
      by_cases happ : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := happ
        simp only at hr
        split at hr
        · rename_i hf
          obtain ⟨L, hL, hlen⟩ := ih f hf (acc := a :: acc) hr
          refine ⟨L, ?_, ?_⟩
          · rw [Red.appArgsAccS, hv]; simpa only [hf, if_true] using hL
          · simp only [List.length_cons] at hlen; lia
        · cases hr
      · have hna : ∀ f a, v ≠ .app f a := fun f a h => happ ⟨f, a, h⟩
        have hm : m = n := by
          cases v <;> first | exact (hna _ _ rfl).elim | (simp only [Option.some.injEq] at hr; exact hr.symm)
        refine ⟨acc, ?_, by lia⟩
        rw [Red.appArgsAccS, hv]
        cases v <;> first | exact (hna _ _ rfl).elim | rfl

/-- **The spine's length is at most the head's handle**: every step of `numArgsS` goes to a strictly smaller
handle, so the count is bounded by the node (and so by `2 ^ 32`, through `LiveE.lt32`). -/
theorem numArgs_le {st : Store} :
    ∀ {h : Handle} {m n : Nat}, Red.numArgsS st h n = some m → m ≤ h + n := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro m n hr
    rw [Red.numArgsS] at hr
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr
      by_cases happ : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := happ
        simp only at hr
        split at hr
        · rename_i hf
          have h2 : f + 1 ≤ h := hf
          have h3 : m ≤ f + (n + 1) := ih f hf hr
          refine Nat.le_trans h3 ?_
          rw [Nat.add_comm n 1, ← Nat.add_assoc]
          exact Nat.add_le_add_right h2 n
        · cases hr
      · have hna : ∀ f a, v ≠ .app f a := fun f a h => happ ⟨f, a, h⟩
        have hm : m = n := by
          cases v <;> first | exact (hna _ _ rfl).elim | (simp only [Option.some.injEq] at hr; exact hr.symm)
        rw [hm]
        exact Nat.le_add_left n h

end ConLecheX86.F2.Prove.F7.WmIota
