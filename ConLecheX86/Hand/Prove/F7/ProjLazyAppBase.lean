import ConLecheX86.Hand.Prove.F7.ProjLazyBase
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.SpineWalk
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.Hand.Prove.F7.ProjLazyLemmas
import ConLecheX86.F2.Store.Facts2
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.Hand.Prove.F7.ProjLazy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

open ConLecheX86.Hand.Model.ProjLazy

noncomputable section

/-! ## Model lemmas -/

/-- The level-list test of the model: a read of the store. -/
theorem ap_lnil (σ : RState) (us : Handle) :
    M3c.levelsNilQH us σ = .ok ((σ.store.viewLs? us == some []), σ) := rfl

/-- A store read of the model. -/
theorem ap_readS {α : Type} {σ : RState} {f : Store → Option α} {a : α} (h : f σ.store = some a) :
    Red.readS f σ = .ok (a, σ) := by
  simp [Red.readS, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

/-- A node read of the model. -/
theorem ap_view {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    Red.view h σ = .ok (v, σ) :=
  ap_readS (f := fun st => st.viewE? h) hv

/-- The spine head read of the model. -/
theorem ap_appFn {σ : RState} {e h : Handle} (hfn : Red.appFnS σ.store e = some h) :
    Red.appFn e σ = .ok (h, σ) :=
  ap_readS (f := fun st => Red.appFnS st e) hfn

/-- The argument count read of the model. -/
theorem ap_numArgs {σ : RState} {e n : Nat} (hn : Red.numArgsS σ.store e 0 = some n) :
    Red.numArgs e σ = .ok (n, σ) :=
  ap_readS (f := fun st => Red.numArgsS st e 0) hn

/-- `plTail` at a body whose head is the constant `kk`: its two tests. -/
theorem ap_tail {L : Lim2} {fe : EnvV} {eg : Bool} {sn i pe hh na b f kh kk us' : Nat} {σ : RState}
    (hfn : Red.appFnS σ.store b = some kh) (hv : σ.store.viewE? kh = some (.const kk us')) :
    plTail L fe eg sn i pe hh na b f σ = (if M3c.wkIs fe kk .natSuccName ∨ opNameH fe kk then pure none
      else if na = 0 then plClosed fe hh f else plSeen L fe eg sn i pe hh na b f) σ := by
  unfold plTail
  rw [ConLecheX86.Prove.F7.RM.bind_ok (ap_appFn hfn), ConLecheX86.Prove.F7.RM.bind_ok (ap_view hv)]

/-- The rest at `proj_lazy__app`: the spine's count and head read. -/
theorem ap_app_run {L : Lim2} {fe : EnvV} {e : Bool} {sn i pe na h : Nat} {σ : RState}
    (hna : Red.numArgsS σ.store pe 0 = some na) (hfn : Red.appFnS σ.store pe = some h) :
    (do
      let na ← Red.numArgs pe
      let h ← Red.appFn pe
      projLazyAtOHF2 L (ConLecheX86.F2.Prove.F7.InstLr.lrH fe) fe e sn i pe h na) σ = projLazyAtOHF2 L (ConLecheX86.F2.Prove.F7.InstLr.lrH fe) fe e sn i pe h na σ := by
  rw [ConLecheX86.Prove.F7.RM.bind_ok (ap_numArgs hna), ConLecheX86.Prove.F7.RM.bind_ok (ap_appFn hfn)]

/-- The head is not a constant: the model answers none. -/
theorem ap_at_notconst {L : Lim2} {fe : EnvV} {e : Bool} {sn i pe h na : Nat} {σ : RState}
    {v : NodeE} (hv : σ.store.viewE? h = some v) (hnc : ∀ c us, v ≠ .const c us) :
    projLazyAtOHF2 L (ConLecheX86.F2.Prove.F7.InstLr.lrH fe) fe e sn i pe h na σ = .ok (none, σ) := by
  unfold projLazyAtOHF2
  rw [ConLecheX86.Prove.F7.RM.bind_ok (ap_view hv)]
  cases v with
  | const c us => exact absurd rfl (hnc c us)
  | _ => rfl

/-- The head is the constant `c us`: the two tests of `reduceNat`'s arms, then `plDef`. -/
theorem ap_at_const {L : Lim2} {fe : EnvV} {e : Bool} {sn i pe h na c us : Nat} {σ : RState}
    (hv : σ.store.viewE? h = some (.const c us)) :
    projLazyAtOHF2 L (ConLecheX86.F2.Prove.F7.InstLr.lrH fe) fe e sn i pe h na σ =
      (if na = 2 ∧ (σ.store.viewLs? us == some []) = true ∧ opNameH fe c = true then
        Except.ok (none, σ)
      else if na = 1 ∧ (σ.store.viewLs? us == some []) = true ∧
        (M3c.wkIs fe c .natSuccName = true ∨ M3c.wkIs fe c .byteArraySizeName = true) then
        Except.ok (none, σ)
      else plDef L fe e sn i pe h c us na σ) := by
  unfold projLazyAtOHF2
  rw [ConLecheX86.Prove.F7.RM.bind_ok (ap_view hv)]
  dsimp only
  rw [ConLecheX86.Prove.F7.RM.bind_ok (ap_lnil σ us)]
  by_cases h1 : na = 2 ∧ (σ.store.viewLs? us == some []) = true ∧ opNameH fe c = true
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1, ConLecheX86.Prove.F7.RM.bind_ok (ap_lnil σ us)]
    by_cases h2 : na = 1 ∧ (σ.store.viewLs? us == some []) = true ∧
        (M3c.wkIs fe c .natSuccName = true ∨ M3c.wkIs fe c .byteArraySizeName = true)
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    · rw [ite_eq_right h2, ite_eq_right h2]; rfl

/-! ## The operation names and the flag byte -/

/-- `wkIs` at `ByteArray.size`. -/
theorem ap_size_iff {fe : EnvV} {c : Handle} :
    M3c.wkIs fe c .byteArraySizeName = true ↔ c = fe.wk.get .byteArraySizeName := by
  first | exact ConLecheX86.Prove.F7.ReduceNat.wkIs_iff | exact beq_iff_eq

theorem ap_get_iff {fe : EnvV} {c : Handle} :
    M3c.wkIs fe c .byteArrayGetAsNatName = true ↔ c = fe.wk.get .byteArrayGetAsNatName := by
  first | exact ConLecheX86.Prove.F7.ReduceNat.wkIs_iff | exact beq_iff_eq

/-- A name node names an operation exactly at the flag numbers 9 to 24. -/
theorem ap_opName_iff {fe : EnvV} {st : Store} {us hs : List (BitVec 32)}
    (hF : ConLecheX86.F2.Prove.F7.ReduceNat.RnFacts fe st us hs) {c : Handle} {v : NodeN}
    (hc : st.node? c = some (.n v)) :
    opNameH fe c = true ↔
      9 ≤ (u64At us (c + 4) >>> 32).toNat % 32 ∧ (u64At us (c + 4) >>> 32).toNat % 32 ≤ 24 := by
  obtain ⟨h23, h24⟩ := hF.2.2.2.1 c v hc
  unfold opNameH
  rw [Bool.or_eq_true, Bool.or_eq_true, ap_size_iff, ap_get_iff]
  constructor
  · rintro ((h | h) | h)
    · obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp h
      have h1 := (hF.2.2.1 c v hc op).mp hop
      have h2 := ConLecheX86.Prove.F7.ReduceNat.ctorIdx_le op
      lia
    · have := h23.mpr h; lia
    · have := h24.mpr h; lia
  · rintro ⟨h9, hle⟩
    by_cases h22 : (u64At us (c + 4) >>> 32).toNat % 32 ≤ 22
    · obtain ⟨op, hop, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.op_of_flag hF hc
        (j := (u64At us (c + 4) >>> 32).toNat % 32 - 9) (by lia) (by lia)
      exact Or.inl (Or.inl (by rw [hop]; rfl))
    · by_cases h : (u64At us (c + 4) >>> 32).toNat % 32 = 23
      · exact Or.inl (Or.inr (h23.mp h))
      · exact Or.inr (h24.mp (by lia))

/-- A name node names no operation at every other flag number. -/
theorem ap_opName_false {fe : EnvV} {st : Store} {us hs : List (BitVec 32)}
    (hF : ConLecheX86.F2.Prove.F7.ReduceNat.RnFacts fe st us hs) {c : Handle} {v : NodeN}
    (hc : st.node? c = some (.n v))
    (hj : ¬ (9 ≤ (u64At us (c + 4) >>> 32).toNat % 32 ∧ (u64At us (c + 4) >>> 32).toNat % 32 ≤ 24)) :
    opNameH fe c = false := by
  cases h : opNameH fe c with
  | false => rfl
  | true => exact absurd ((ap_opName_iff hF hc).mp h) hj

/-- `cmpl $16, %eax; jbe` taken after `subl $8, %eax`: the flag is at most 24. -/
theorem ap_fl_le24 {F : Nat} (hF : F < 32) (h9 : 9 ≤ F)
    (h : (16#32).ult (BitVec.ofNat 32 F - 8#32) = false) : F ≤ 24 := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub,
    BitVec.toNat_ofNat] at h
  lia

/-- `cmpl $16, %eax; jbe` not taken: the flag is over 24. -/
theorem ap_fl_gt24 {F : Nat} (hF : F < 32) (h9 : 9 ≤ F)
    (h : (16#32).ult (BitVec.ofNat 32 F - 8#32) = true) : 24 < F := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat] at h
  lia

/-- H slot 101 lies 404 bytes into the H area. -/
theorem ap_hs_off101 (a : BitVec 64) : (a + 8596#64 - (a + 8192#64)).toNat = 404 := by
  rw [show a + 8596#64 - (a + 8192#64) = 404#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; rfl

/-! ## Store and word facts -/

/-- `cmpl 8212(%r14), %edx` taken: the name is the H slot's. -/
theorem ap_slot_eq {us hs : List (BitVec 32)} {i j w : Nat} (hu : us.getD i 0 = BitVec.ofNat 32 w)
    (hw : w < 2 ^ 32) (h : us.getD i 0#32 = hs.getD j 0#32) : w = (hs.getD j 0).toNat := by
  have h2 : us.getD i 0 = hs.getD j 0 := h
  rw [hu] at h2
  rw [← h2, BitVec.toNat_ofNat]
  lia

/-- `cmpl 8212(%r14), %edx` not taken: the name is not the H slot's. -/
theorem ap_slot_ne {us hs : List (BitVec 32)} {i j w : Nat} (hu : us.getD i 0 = BitVec.ofNat 32 w)
    (hw : w < 2 ^ 32) (h : (us.getD i 0#32 == hs.getD j 0#32) = false) : w ≠ (hs.getD j 0).toNat := by
  intro he
  have h2 : us.getD i 0#32 = hs.getD j 0#32 := by
    have h3 : us.getD i 0 = hs.getD j 0 := by
      rw [hu]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, ← he]
      lia
    exact h3
  rw [h2] at h
  simp at h

/-- A name that is not the well-known one. -/
theorem ap_wk_false {fe : EnvV} {c : Handle} {w : WkN} (h : c ≠ fe.wk.get w) : M3c.wkIs fe c w = false := by
  cases hw : M3c.wkIs fe c w with
  | false => rfl
  | true => exact absurd (ConLecheX86.Prove.F7.ReduceNat.wkIs_iff.mp hw) h

end

end ConLecheX86.Hand.Prove.F7.ProjLazy
