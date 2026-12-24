import ConLecheX86.F2.Prove.F7.Infer.BodyRet
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.M3b.Runs
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.ByteLitC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Simple
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body

/-! ## Store facts at a node -/

theorem sim_entry {st : Store} {i : Nat} {v : NodeE} (hv : st.viewE? i = some v) :
    ∃ ent, st.nodes[i]? = some ent ∧ ent.node = .e v := by
  have hn : st.nodes[i]?.map Entry.node = some (.e v) := ConLecheX86.Link.node?_of_viewE hv
  exact Option.map_eq_some_iff.1 hn

theorem sim_fields {st : Store} {us : List (BitVec 32)} {i : Nat} {v : NodeE} (har : ArenaOK2 st us)
    (hv : st.viewE? i = some v) : FieldsOK2 us i (.e v) := by
  obtain ⟨ent, he, hnode⟩ := sim_entry hv
  have h := (har.node i ent he).2
  rw [hnode] at h
  exact h

theorem sim_fits {st : Store} {i : Nat} {v : NodeE} (hwf : st.WF) (hv : st.viewE? i = some v) :
    Node.fits (.e v) = true := by
  obtain ⟨ent, he, hnode⟩ := sim_entry hv
  have h := hwf.fits i ent he
  rw [hnode] at h
  exact h

theorem sim_liveE_of_node {st : Store} {h : Nat} {v : NodeE} (hn : st.node? h = some (.e v)) : LiveE st h := by
  have hv : st.viewE? h = some v := by
    show (match st.node? h with | some (.e v) => some v | _ => none) = some v
    rw [hn]
  show (st.viewE? h).isSome = true
  rw [hv]; rfl

theorem sim_liveE_of_decode {st : Store} {h : Nat} (hd : (st.decodeE h).isSome) : LiveE st h := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  exact sim_liveE_of_node hv

theorem sim_liveL_of_view {st : Store} {h : Nat} {v : NodeL} (hv : st.viewL? h = some v) : LiveL st h := by
  show (st.viewL? h).isSome = true
  rw [hv]; rfl

theorem sim_liveL_of_decode {st : Store} {h : Nat} (hd : (st.decodeL h).isSome) : LiveL st h := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.1 hd
  have hi := ConLecheX86.Link.decodeL_inv hU
  cases U with
  | zero =>
    exact sim_liveL_of_view (hi : st.viewL? h = some .zero)
  | succ U' =>
    obtain ⟨a, ha, -⟩ := (hi : ∃ a, st.viewL? h = some (.succ a) ∧ a < h ∧ st.decodeL a = some U')
    exact sim_liveL_of_view ha
  | max U1 U2 =>
    obtain ⟨a, b, ha, -⟩ := (hi : ∃ a b, st.viewL? h = some (.max a b) ∧ a < h ∧ b < h ∧
        st.decodeL a = some U1 ∧ st.decodeL b = some U2)
    exact sim_liveL_of_view ha
  | imax U1 U2 =>
    obtain ⟨a, b, ha, -⟩ := (hi : ∃ a b, st.viewL? h = some (.imax a b) ∧ a < h ∧ b < h ∧
        st.decodeL a = some U1 ∧ st.decodeL b = some U2)
    exact sim_liveL_of_view ha
  | param nm =>
    obtain ⟨a, ha, -⟩ := (hi : ∃ nh, st.viewL? h = some (.param nh) ∧ nh < h ∧ st.decodeN nh = some nm)
    exact sim_liveL_of_view ha

theorem sim_words3 (v : NodeE) : 3 ≤ Node.words (.e v) := by
  cases v with
  | natLit w =>
    show 3 ≤ (if w < 2 ^ 64 then 3 else 5 + limbs w)
    split <;> omega
  | _ => first | exact Nat.le_refl 3 | exact Nat.le_succ 3

/-- A live expression node that is not a 12-byte node lies inside the arena (its first six units: three words) and
below `2^32`. -/
theorem sim_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {i : Nat} {v : NodeE}
    (hv : st.viewE? i = some v) (hsm : Node.small (.e v) = false) : i + 6 ≤ img.us.length ∧ i < 2 ^ 32 := by
  obtain ⟨ent, he, hnode⟩ := sim_entry hv
  have hs := hok.wf2.span i ent he
  have hs2 : (i : Nat) + ent.node.units ≤ st.top := hs.2
  have h3 : 6 ≤ ent.node.units := by
    rw [hnode]; unfold Node.units; rw [hsm]; have := sim_words3 v; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have := hok.wf2.top_le
  have := hok.wf2.cap_le
  rw [hok.arena.len]
  constructor <;> omega

theorem sim_liveL_lt32 {st : Store} {h : Nat} (hwf : st.WF) (hl : LiveL st h) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  exact (handle_bounds hwf (ConLecheX86.Link.node?_of_viewL hv)).2

/-- The children of a `sort` node: its level is live. -/
theorem sim_sort_kid {st : Store} (hwf : st.WF) {i u : Nat} (hv : st.viewE? i = some (.sort u)) : LiveL st u := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  have he : st.decodeE i = (st.decodeL u).map ConLeche.Expr.sort := ConLecheX86.Link.decodeE_of_view hwf hv
  rw [he, Option.isSome_map] at hs
  exact sim_liveL_of_decode hs

/-- The children of an `fvar` node: its type is live. -/
theorem sim_fvar_kid {st : Store} (hwf : st.WF) {i idx ty : Nat} (hv : st.viewE? i = some (.fvar idx ty)) :
    LiveE st ty := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  have he : st.decodeE i = (st.decodeE ty).map (ConLeche.Expr.fvar (Store.numIn st.ctx i idx)) := ConLecheX86.Link.decodeE_of_view hwf hv
  rw [he, Option.isSome_map] at hs
  exact sim_liveE_of_decode hs

/-! ## Word indices and values in the forms the stepper leaves -/

/-- The two units of a packed word: `u64At us j = pack a b` puts `a` in unit `j` and `b` in unit `j + 1`. -/
theorem sim_u64_pack {us : List (BitVec 32)} {j a b : Nat} (h : u64At us j = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : us.getD j 0 = BitVec.ofNat 32 a ∧ us.getD (j + 1) 0 = BitVec.ofNat 32 b := by
  have hn := congrArg BitVec.toNat h
  rw [pack_toNat ha hb] at hn
  unfold u64At at hn
  rw [BitVec.toNat_append_eq_mul_add] at hn
  have h0 := (us.getD j 0).isLt
  have h1 := (us.getD (j + 1) 0).isLt
  constructor
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega

/-- A field half read as a unit (`movl c(%r15,%rbx,4), %eax`), zero-extended into the 64-bit register. -/
theorem sim_unit_val {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD j 0#32)).toNat = a := by
  rw [BitVec.toNat_setWidth, show (0#32 : BitVec 32) = 0 from rfl, hf, BitVec.toNat_ofNat]
  omega

/-! ## The size of a natural literal: the F_BIGNAT bit, the limb count -/

theorem sim_bit11 (w : BitVec 64) : (BitVec.setWidth 32 w &&& 2048#32 = 0#32) ↔ fld w 11 1 = 0 := by
  have hf : fld w 11 1 = w.toNat / 2 ^ 11 % 2 := rfl
  rw [hf]
  constructor
  · intro h
    have h' := congrArg (fun x : BitVec 32 => x.toNat.testBit 11) h
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.testBit_and, Nat.testBit_mod_two_pow,
      BitVec.toNat_ofNat] at h'
    have e1 : (2048 % 2 ^ 32).testBit 11 = true := by decide
    have e2 : (0 % 2 ^ 32).testBit 11 = false := by decide
    rw [e1, e2] at h'
    simp only [Nat.testBit_eq_decide_div_mod_eq] at h'
    simp at h'
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.testBit_and, Nat.testBit_mod_two_pow,
      BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_testBit]
    by_cases hi : i = 11
    · subst hi
      have : w.toNat.testBit 11 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
      simp [this]
    · have : (2048 % 2 ^ 32).testBit i = false := by
        rw [show (2048 % 2 ^ 32) = 2 ^ 11 by decide, Nat.testBit_two_pow]; simp; omega
      simp [this]

/-- The F_BIGNAT test on the header UNIT (`testl $2048, 0(%r15,%rbx,4)`), as a field of `hdrAt`. -/
theorem sim_bit11u (w : BitVec 32) : (w &&& 2048#32 = 0#32) ↔ fld (w.setWidth 64) 11 1 = 0 := by
  have h := sim_bit11 (w.setWidth 64)
  rwa [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq] at h

theorem sim_small_size {v : Nat} (h : v < 2 ^ 64) : ConLeche.Cached.natSizeBytes v = 8 := by
  show 8 * (v.log2 / 64 + 1) = 8
  by_cases h0 : v = 0
  · subst h0; simp [Nat.log2_zero]
  · have := (Nat.log2_lt h0).2 h
    omega

theorem sim_big_size {v : Nat} (h : 2 ^ 64 ≤ v) : ConLeche.Cached.natSizeBytes v = 8 * limbs v := by
  have h0 : v ≠ 0 := by omega
  show 8 * (v.log2 / 64 + 1) = 8 * (if v = 0 then 0 else Nat.log2 v / 64 + 1)
  rw [ite_cond_eq_false _ _ (eq_false h0)]

/-! ## The model's clauses -/

section Model

variable (L : Lim2) (K : EnvV → Nat → Bool → KnotH)

theorem sim_viewE {σ : RState} {i : Nat} {v : NodeE} (hv : σ.store.viewE? i = some v) :
    viewE i σ = .ok (v, σ) :=
  ConLecheX86.Link.viewE_ok.2 ⟨hv, rfl⟩

/-- The `sort` clause. -/
theorem bm_sort {n : Nat} {x : HFD} {fe : EnvV} {e : Bool} {σ : RState} {u : Nat}
    (hv : σ.store.viewE? x.i = some (.sort u)) :
    bodyM L K n x fe e σ = (do let su ← mkLF2 (.succ u); mkEF2 (.sort su)) σ := by
  rw [bodyM_other hv (by simp [tagOf])]
  obtain ⟨i, f, d⟩ := x
  have h1 := sim_viewE hv
  cases f
  · show (viewE i >>= _) σ = _
    rw [RM.bind_ok h1]
  · show (viewE i >>= _) σ = _
    rw [RM.bind_ok h1]
    show (viewE i >>= _) σ = _
    rw [RM.bind_ok h1]

/-- The `fvar` clause. -/
theorem bm_fvar {n : Nat} {x : HFD} {fe : EnvV} {e : Bool} {σ : RState} {idx ty : Nat}
    (hv : σ.store.viewE? x.i = some (.fvar idx ty)) :
    bodyM L K n x fe e σ =
      (if idx < x.d ∨ 2 ^ 29 ≤ idx then pure ty else failE (.invalid "free variable out of scope") : RM Handle) σ := by
  rw [bodyM_other hv (by simp [tagOf])]
  obtain ⟨i, f, d⟩ := x
  have h1 := sim_viewE hv
  cases f
  · show (viewE i >>= _) σ = _
    rw [RM.bind_ok h1]
  · show (viewE i >>= _) σ = _
    rw [RM.bind_ok h1]
    show (viewE i >>= _) σ = _
    rw [RM.bind_ok h1]

/-- The clause of a literal of bytes, at both grades: `litTypeH` at the node's word 1. -/
theorem bm_strLit {n : Nat} {x : HFD} {fe : EnvV} {e : Bool} {σ : RState} {w : Nat}
    (hv : σ.store.viewE? x.i = some (.strLit w)) : bodyM L K n x fe e σ = litTypeHF2 fe w σ := by
  rw [bodyM_other hv (by simp [tagOf])]
  obtain ⟨i, f, d⟩ := x
  have h1 := sim_viewE hv
  cases f
  · show (viewE i >>= _) σ = _
    rw [RM.bind_ok h1]
  · show (viewE i >>= _) σ = _
    rw [RM.bind_ok h1]
    show (viewE i >>= _) σ = _
    rw [RM.bind_ok h1]

/-- The `natLit` clause, on the answer `true` of the basis test, a size not above the bound, and the tail's run. -/
theorem ib_natLit (k : KnotH) {fe : EnvV} {d i : Nat} {σ σ1 σ2 : RState} {v r : Nat}
    (hv : σ.store.viewE? i = some (.natLit v)) (hlit : fe.natLitH σ = .ok (true, σ1))
    (hsz : ¬ ConLeche.Cached.natSizeBytes v > σ1.maxNatSize)
    (htail : (do let ni ← nameNat fe; let nil ← lsNilF2; mkEF2 (.const ni nil)) σ1 = .ok (r, σ2)) :
    inferBodyHF2 k fe d i σ = .ok (r, σ2) := by
  have h1 := sim_viewE hv
  show (viewE i >>= _) σ = _
  rw [RM.bind_ok h1]
  show (fe.natLitH >>= _) σ = _
  rw [RM.bind_ok hlit]
  show ((((fun s : RState => s.maxNatSize) <$> get) : RM Nat) >>= _) σ1 = _
  rw [RM.bind_ok (rfl : (((fun s : RState => s.maxNatSize) <$> get) : RM Nat) σ1 = .ok (σ1.maxNatSize, σ1))]
  simp only [hsz, if_false, ite_false, ↓reduceIte]
  exact htail

theorem ib_natLitS {pk : Handle → RM (Option Handle)} (k : KnotH) {fe : EnvV} {d i : Nat} {σ σ1 σ2 : RState} {v r : Nat}
    (hv : σ.store.viewE? i = some (.natLit v)) (hlit : fe.natLitH σ = .ok (true, σ1))
    (hsz : ¬ ConLeche.Cached.natSizeBytes v > σ1.maxNatSize)
    (htail : (do let ni ← nameNat fe; let nil ← lsNilF2; mkEF2 (.const ni nil)) σ1 = .ok (r, σ2)) :
    inferBodySHF2 pk k fe d i σ = .ok (r, σ2) := by
  have h1 := sim_viewE hv
  show (viewE i >>= _) σ = _
  rw [RM.bind_ok h1]
  show (fe.natLitH >>= _) σ = _
  rw [RM.bind_ok hlit]
  show ((((fun s : RState => s.maxNatSize) <$> get) : RM Nat) >>= _) σ1 = _
  rw [RM.bind_ok (rfl : (((fun s : RState => s.maxNatSize) <$> get) : RM Nat) σ1 = .ok (σ1.maxNatSize, σ1))]
  simp only [hsz, ↓reduceIte]
  exact htail

theorem bm_simple {n : Nat} {x : HFD} {fe : EnvV} {e : Bool} {σ : RState} {v : NodeE} {r : Nat} {σ' : RState}
    (hv : σ.store.viewE? x.i = some v) (hn : tagOf (.e v) ≠ 5)
    (hio : x.f = true → inferBodyIOHF2 (K fe n e) fe x.d x.i σ = inferBodyHF2 (K fe n e).ioView fe x.d x.i σ)
    (hS : ∀ pk k, inferBodySHF2 pk k fe x.d x.i σ = .ok (r, σ'))
    (h : ∀ k, inferBodyHF2 k fe x.d x.i σ = .ok (r, σ')) (hn8 : tagOf (.e v) ≠ 8 := by simp [tagOf]) :
    bodyM L K n x fe e σ = .ok (r, σ') := by
  rw [bodyM_other hv hn hn8]
  obtain ⟨i, f, d⟩ := x
  cases f
  · show inferBodySHF2 (probeU fe e .infer) (K fe n e) fe d i σ = _
    exact hS _ _
  · show inferBodyIOHF2 (K fe n e) fe d i σ = _
    rw [hio rfl]
    exact h _

theorem io_natLit {k : KnotH} {fe : EnvV} {d i : Nat} {σ : RState} {v : Nat}
    (hv : σ.store.viewE? i = some (.natLit v)) :
    inferBodyIOHF2 k fe d i σ = inferBodyHF2 k.ioView fe d i σ := by
  have h1 := sim_viewE hv
  show (viewE i >>= _) σ = _
  rw [RM.bind_ok h1]

theorem io_const {k : KnotH} {fe : EnvV} {d i : Nat} {σ : RState} {nm us : Nat}
    (hv : σ.store.viewE? i = some (.const nm us)) :
    inferBodyIOHF2 k fe d i σ = inferBodyHF2 k.ioView fe d i σ := by
  have h1 := sim_viewE hv
  show (viewE i >>= _) σ = _
  rw [RM.bind_ok h1]

end Model

/-! ## One cut per arm: its label -/

section Arms

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The one cut of an arm. -/
inductive ACut where
  | arm

def acuts (lab : String) (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (v : NodeE) : Cuts ACut where
  lab | .arm => lab
  pre | .arm => ArmPre W n y t v
  mem | .arm => fun _ => SepProp.Satisfies (ArmMem W y R ra t)
  meas | .arm => fun _ => 0

/-- The memory of an arm at the body's `rsp` (`s.rsp = t.rsp - 88`), with `S`, `B` the registers' values. -/
def AMem (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (S B b : BitVec 64) :
    SepProp :=
  bret_FrameS ra t b ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B y.x ∗ KnotWords S y.lim y.φ y.e ∗
    memRegion y.lo (b.toNat - y.lo.toNat)) ∗ R)

theorem amem_of {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {R : SepProp} {ra : Int64} {t : MachineData} {S B b : BitVec 64}
    (hb : t.regs.rsp.toBitVec = b + 88#64) (hsb : b = t.regs.rsp.toBitVec - 88#64) (hS : y.S = S) (hB : y.B = B) :
    ArmMem W y R ra t ⊢ AMem W y R ra t S B b := by
  simp only [ArmMem, AMem]
  rw [bret_frame_rel hb, ← hsb, hS, hB]
  exact SepProp.entails_refl _

/-- The common facts at an arm's label. -/
theorem arm_facts {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {t : MachineData} {v : NodeE} {s : MachineData}
    (hpre : ArmPre W n y t v s) :
    t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64 ∧ 88 ≤ t.regs.rsp.toBitVec.toNat ∧
      s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 ∧
      y.lo.toNat + cStackSlack ≤ s.regs.rsp.toBitVec.toNat + 88 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
      StackArea y.lo (s.regs.rsp.toBitVec - 8#64) ∧ y.S = s.regs.r14.toBitVec ∧ y.B = s.regs.r15.toBitVec := by
  obtain ⟨hsp, -, -, h14, h15, -, -, -, -, hentry, -⟩ := hpre
  obtain ⟨hS14, hB15, hal, hlim, harea, hlo, -⟩ := hentry
  have hb := bret_t_of_s hsp
  have ht88 : 88 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 := by rw [hsp]; exact bret_sub88 ht88
  refine ⟨hb, ht88, hsn, by omega, by omega, ?_, by rw [h14, hS14], by rw [h15, hB15]⟩
  have := harea.below (n := 96) (by unfold cStackSlack at hlo; omega)
  rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; bv_omega] at this

theorem sim_end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- The jump to `infer_body__ret`, closed by `body_ret`. -/
theorem to_ret {k : Nat} (hk : XInfixAt InferBody.code k) {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {R : SepProp}
    {ra : Int64} {t : MachineData} {post : MachineState → Prop}
    (hpost : ∀ st, (bodyC L W K n).Outcome 0 y R ra t st → post st)
    {s' : MachineData} {M : DataMem → Prop} (v : Handle) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat)
    (hpre : RetPre L W K n y t v σ' x' φ' s') (hm : ∀ m, M m → m ⊨ RetMem W y R ra t x' φ') :
    ExitS (fun a s' => Runs a s' post) (Kraken.Labels.label! "infer_body__ret") s' M :=
  exit_runs fun m hmm => Runs.mono (body_ret L W K hk n y R ra t v σ' x' φ' s' hpre m (hm m hmm)) hpost

/-! ## `infer_body__sort`: `st_mk_lsucc(u)`, `st_mk_sort(su)` -/

theorem sort_region {k : Nat} (hk : XInfixAt InferBody.code k) {nd1 nd2 : Nat}
    (hls : (mkLSuccK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd1).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hms : (mkSortK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd2).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hn1 : nd1 + 512 ≤ cStackSlack) (hn2 : nd2 + 512 ≤ cStackSlack)
    (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (u : Nat) :
    (acuts W "infer_body__sort" n y R ra t (.sort u)).Region ((bodyC L W K n).Outcome 0 y R ra t) .arm := by
  xenter hk
  have hpre' := hpre
  obtain ⟨hb, ht88, hsn, hlo', hal0, harea8, hS, hB⟩ := arm_facts W hpre
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hax, hentry, hview, hrep, hacc⟩ := hpre
  obtain ⟨hS14, hB15, hal, hlim, harea, hlo, hφn, hφt, hd64, hi32⟩ := id hentry
  have hfo : u64At y.x.img.us (y.a.i + 2) = pack u 0 := sim_fields hrep.1.arena hview
  obtain ⟨hi3, -⟩ := sim_span hrep.1 hview rfl
  have hu := sim_sort_kid hrep.1.wf hview
  have hu32 := sim_liveL_lt32 hrep.1.wf hu
  obtain ⟨hu2, -⟩ := sim_u64_pack hfo hu32 (by decide)
  have hBw : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := hB ▸ hacc.1.2.1
  refine bret_wpS_ent (amem_of W hb hsp hS hB) ?_
  simp only [AMem, bret_FrameS, KCells, StoreCells2]
  xrun hk
  xcallK hls with (⟨y.S, y.B, y.fe, y.x, y.σ, y.φ, y.e, y.lo, y.lim, u⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle)
    (frame := F1)
  case hmem =>
    simp only [KAt, KCells, StoreCells2]
    rw [hS, hB]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs =>
    refine ⟨?_, hu⟩
    show (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = u
    rw [hbx]
    exact sim_unit_val hu2 hu32
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlo
  case hneed => show y.lo.toNat + nd1 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hn1 hlo'; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (sim_end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt]
    have hm1' : mkLF2 (.succ u) y.σ = .ok (v1, σ1) := hm1
    have hφ1' : φ1 ≤ y.φ := hφ1
    obtain ⟨hr1, hl1⟩ := hres1
    have hv132 := sim_liveL_lt32 hrep1.1.wf hl1
    xrun hk
    xcallK hms with (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, v1⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle)
      (frame := F2)
    case hmem =>
      simp only [KAt]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs => exact ⟨zx32 hr1 hv132, hl1⟩
    case hrep => exact hrep1
    case hn => show φ1 ≤ fuelTop; omega
    case htop => show φ1 ≤ fuelTop; omega
    case hlo => exact hlo
    case hneed => show y.lo.toNat + nd2 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hn2 hlo'; omega
    case hacc => exact hacc.of_geom hgeo1
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (sim_end_any hm' (by xent))))
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [KAt]
      have hm2' : mkEF2 (.sort v1) σ1 = .ok (v2, σ2) := hm2
      have hφ2' : φ2 ≤ φ1 := hφ2
      obtain ⟨hr2, hl2⟩ := hres2
      xrun hk stops ["infer_body__ret"]
      refine to_ret L W K hk (fun _ h => Or.inl h) v2 σ2 x2 φ2
        ⟨hsp, rfl, hkept, h14, h15, hr2, hentry, (bm_sort L K hview).trans ((RM.bind_ok hm1').trans hm2'), hl2,
          hrep2, hgeo1.trans hgeo2, hext1.trans hext2, by omega, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)⟩ ?_
      intro m hm
      simp only [RetMem]
      rw [bret_frame_rel hb, ← hsp]
      simp only [bret_FrameS]
      xsep hm

/-- **`infer_body__sort` meets its interface** (`ArmGoal`). -/
theorem sort_arm {k : Nat} (hk : XInfixAt InferBody.code k) {nd1 nd2 : Nat}
    (hls : (mkLSuccK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd1).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hms : (mkSortK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd2).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hn1 : nd1 + 512 ≤ cStackSlack) (hn2 : nd2 + 512 ≤ cStackSlack)
    (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (u : Nat) :
    ArmGoal L W K "infer_body__sort" n y R ra t (.sort u) := by
  intro s hpre m hm
  exact (acuts W "infer_body__sort" n y R ra t (.sort u)).runs_label
    (fun | .arm => sort_region L W K hk hls hms hn1 hn2 n y R ra t u) .arm rfl (s := { s with dmem := m }) hpre hm

/-! ## `infer_body__fvar`: the number against the depth and the least name, the type -/

theorem fvar_region {k : Nat} (hk : XInfixAt InferBody.code k)
    (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (idx ty : Nat) :
    (acuts W "infer_body__fvar" n y R ra t (.fvar idx ty)).Region ((bodyC L W K n).Outcome 0 y R ra t) .arm := by
  xenter hk
  obtain ⟨hb, ht88, hsn, hlo', hal0, harea8, hS, hB⟩ := arm_facts W hpre
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hax, hentry, hview, hrep, hacc⟩ := hpre
  obtain ⟨hS14, hB15, hal, hlim, harea, hlo, hφn, hφt, hd64, hi32⟩ := id hentry
  have hfo : u64At y.x.img.us (y.a.i + 2) = pack idx ty := sim_fields hrep.1.arena hview
  obtain ⟨hi3, -⟩ := sim_span hrep.1 hview rfl
  have hty := sim_fvar_kid hrep.1.wf hview
  have hty32 := hty.lt32 hrep.1.wf
  have hidx32 : idx < 2 ^ 32 := of_decide_eq_true (sim_fits hrep.1.wf hview)
  obtain ⟨hu2, hu3⟩ := sim_u64_pack hfo hidx32 hty32
  have hBw : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := hB ▸ hacc.1.2.1
  refine bret_wpS_ent (amem_of W hb hsp hS hB) ?_
  simp only [AMem, bret_FrameS, KCells, StoreCells2]
  xrun hk stops ["infer_body__ret"]
  all_goals first
  | (xend
     exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept (sim_end_any hm (by xent)))
  | skip
  all_goals
    have hor : idx < y.a.d ∨ 2 ^ 29 ≤ idx := by
      first
      | (left
         have hc : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).ult s.regs.r12.toBitVec = true := by assumption
         rw [hbx] at hc
         simp only [BitVec.ult, decide_eq_true_eq] at hc
         rw [sim_unit_val hu2 hidx32, h12] at hc
         exact hc)
      | (right
         have hc : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).ult 536870912#64 = false := by assumption
         rw [hbx] at hc
         simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hc
         rw [sim_unit_val hu2 hidx32] at hc
         exact hc)
    have hrax : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = ty := by
      rw [hbx]; exact sim_unit_val hu3 hty32
    refine to_ret L W K hk (fun _ h => Or.inl h) ty y.σ y.x y.φ
      ⟨hsp, hdf, hkept, h14, h15, hrax, hentry, (bm_fvar L K hview).trans (by rw [ite_cond_eq_true _ _ (eq_true hor)]; rfl), hty,
        hrep, ConLecheX86.F2.Prove.F7.KGeom.refl y.x, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ ?_
    intro m hm
    simp only [RetMem]
    rw [bret_frame_rel hb, ← hsp]
    simp only [bret_FrameS, KCells, StoreCells2]
    rw [hS, hB]
    xsep hm

/-- **`infer_body__fvar` meets its interface** (`ArmGoal`). -/
theorem fvar_arm {k : Nat} (hk : XInfixAt InferBody.code k)
    (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (idx ty : Nat) :
    ArmGoal L W K "infer_body__fvar" n y R ra t (.fvar idx ty) := by
  intro s hpre m hm
  exact (acuts W "infer_body__fvar" n y R ra t (.fvar idx ty)).runs_label
    (fun | .arm => fvar_region L W K hk n y R ra t idx ty) .arm rfl (s := { s with dmem := m }) hpre hm

/-- `lit_ok`'s model `litOkM` at the `Nat` mask (M3a's `Red.natLitH`, lookups of the interned names) runs, at a state
the image stands for, as M3b's basis test `fe.natLitH` (M4a's lookups by the well-known handles `fe.wk`): the same
answer and the same state. A hypothesis of the `Nat` literal's arm. -/
def LitOkEq (W : KView) : Prop :=
  ∀ (fe : EnvV) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ σ1 : RState) (b : Bool) (e : Bool),
    KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → litOkM ⟨1⟩ fe e σ = .ok (b, σ1) →
    fe.natLitH σ = .ok (b, σ1)

/-- A fact kept away from the side-condition solvers of `xrun` (their `assumption` test unfolds every equation of
the context at default transparency; the model's runs are expensive to unfold). -/
structure Keep (p : Prop) : Prop where
  out : p

theorem sim_h82 {hs : List (BitVec 32)} {j : Nat} (hj : j < hs.length) :
    (BitVec.setWidth 64 (hs.getD j 0#32)).toNat = (hs.getD j 0).toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (hs.getD j 0#32).isLt (by decide))

/-! ## `infer_body__strlit`: `lit_type` -/

set_option maxRecDepth 100000 in
theorem strlit_region {k : Nat} (hk : XInfixAt InferBody.code k) {nd : Nat}
    (hlt : (litTypeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "lit_type"))
    (hnd : nd + 512 ≤ cStackSlack)
    (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (sx : Nat) :
    (acuts W "infer_body__strlit" n y R ra t (.strLit sx)).Region ((bodyC L W K n).Outcome 0 y R ra t) .arm := by
  xenter hk
  obtain ⟨hb, ht88, hsn, hlo', hal0, harea8, hS, hB⟩ := arm_facts W hpre
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hax, hentry, hview, hrep, hacc⟩ := hpre
  obtain ⟨hS14, hB15, hal, hlim, harea, hlo, hφn, hφt, hd64, hi32⟩ := id hentry
  refine bret_wpS_ent (amem_of W hb hsp hS hB) ?_
  simp only [AMem, bret_FrameS]
  xrun hk
  xcallK hlt with (⟨y.S, y.B, y.fe, y.x, y.σ, y.φ, y.e, y.lo, y.lim, ⟨y.a.i, sx⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) LTA)
    (frame := F1)
  case hmem =>
    simp only [KAt]
    rw [hS, hB]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨hbx, hview⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlo
  case hneed => show y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hnd hlo'; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (sim_end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt, KCells]
    rw [hS]
    xrun hk stops ["infer_body__ret"]
    refine to_ret L W K hk (fun _ h => Or.inl h) v1 σ1 x1 φ1
      ⟨hsp, rfl, hkept, h14, h15, hres1.1, hentry, (bm_strLit L K hview).trans hm1, hres1.2, hrep1, hgeo1, hext1, hφ1,
        hext1_pk⟩ ?_
    intro m hm
    simp only [RetMem]
    rw [bret_frame_rel hb, ← hsp]
    simp only [bret_FrameS, KCells]
    rw [hS]
    xsep hm

/-- **`infer_body__strlit` meets its interface** (`ArmGoal`). -/
theorem strlit_arm {k : Nat} (hk : XInfixAt InferBody.code k) {nd : Nat}
    (hlt : (litTypeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "lit_type"))
    (hnd : nd + 512 ≤ cStackSlack)
    (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (sx : Nat) :
    ArmGoal L W K "infer_body__strlit" n y R ra t (.strLit sx) := by
  intro s hpre m hm
  exact (acuts W "infer_body__strlit" n y R ra t (.strLit sx)).runs_label
    (fun | .arm => strlit_region L W K hk hlt hnd n y R ra t sx) .arm rfl (s := { s with dmem := m }) hpre hm

/-! ## `infer_body__natlit`, `infer_body__natres`: `lit_ok(1)`, the size bound, then `BI_NAT` -/

theorem sim_span_big {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {i v : Nat}
    (hv : st.viewE? i = some (.natLit v)) (hbig : 2 ^ 64 ≤ v) : i + 10 ≤ img.us.length := by
  obtain ⟨ent, he, hnode⟩ := sim_entry hv
  have hs := hok.wf2.span i ent he
  have hs2 : (i : Nat) + ent.node.units ≤ st.top := hs.2
  have h5 : 10 ≤ ent.node.units := by
    rw [hnode]
    have hw : 5 ≤ Node.words (.e (.natLit v)) := by
      show 5 ≤ (if v < 2 ^ 64 then 3 else 5 + limbs v)
      rw [ite_cond_eq_false _ _ (eq_false (by omega))]
      omega
    unfold Node.units
    rw [show Node.small (.e (.natLit v)) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  have := hok.wf2.top_le
  rw [hok.arena.len]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem natlit_region {k : Nat} (hk : XInfixAt InferBody.code k) {nd : Nat}
    (hlo_ : (litOkK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "lit_ok")) (hlq : LitOkEq W)
    (hnd : nd + 512 ≤ cStackSlack)
    (hH : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → InferH fe σ.store x.hs)
    (hHl : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → 83 ≤ x.hs.length)
    (hmx : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault)
    (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : Nat) :
    (acuts W "infer_body__natlit" n y R ra t (.natLit v)).Region ((bodyC L W K n).Outcome 0 y R ra t) .arm := by
  xenter hk
  obtain ⟨hb, ht88, hsn, hlo', hal0, harea8, hS, hB⟩ := arm_facts W hpre
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hax, hentry, hview, hrep, hacc⟩ := hpre
  obtain ⟨hS14, hB15, hal, hlim, harea, hlo, hφn, hφt, hd64, hi32⟩ := id hentry
  refine bret_wpS_ent (amem_of W hb hsp hS hB) ?_
  simp only [AMem, bret_FrameS]
  xrun hk
  xcallK hlo_ with (⟨y.S, y.B, y.fe, y.x, y.σ, y.φ, y.e, y.lo, y.lim, ⟨1⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) N1)
    (frame := F1)
  case hmem =>
    simp only [KAt]
    rw [hS, hB]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨(rfl : (1#64 : BitVec 64).toNat % 2 ^ 32 = 1), Or.inl rfl⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlo
  case hneed => show y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hnd hlo'; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (sim_end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hm1' : y.fe.natLitH y.σ = .ok (v1, σ1) := hlq _ _ _ _ _ y.e hrep hm1
    have hφ1' : φ1 ≤ y.φ := hφ1
    have hres1' : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
    have hacc1 := hacc.of_geom hgeo1
    have hl83 : 83 ≤ x1.hs.length := hHl _ _ _ hrep1
    have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x1.hs.length) := hS ▸ hacc1.2.2.2.1
    have hBw : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hB ▸ hacc1.1.2.1
    have hIH := hH _ _ _ hrep1
    have hview1 : σ1.store.viewE? y.a.i = some (.natLit v) := hext1.viewE? hview
    obtain ⟨hi3, -⟩ := sim_span hrep1.1 hview1 rfl
    have hmx1 : σ1.maxNatSize = ConLeche.Cached.maxNatSizeDefault := hmx _ _ _ hrep1
    have hpay : PayloadOK2 σ1.store x1.img.us := (ConLecheX86.F2.Prove.F7.KView.withEnv W).payload hrep1.2.1
    have hnode1 : σ1.store.node? y.a.i = some (.e (.natLit v)) := ConLecheX86.Link.node?_of_viewE hview1
    have hnb : (fld ((x1.img.us.getD y.a.i 0#32).setWidth 64) 11 1 = 1) = (2 ^ 64 ≤ v) := hpay.natBit2 _ _ hnode1
    have hfl : fld ((x1.img.us.getD y.a.i 0#32).setWidth 64) 11 1 < 2 := Nat.mod_lt _ (by decide)
    have hK : Keep (y.fe.natLitH y.σ = .ok (v1, σ1) ∧ y.σ.store.viewE? y.a.i = some (.natLit v) ∧
        σ1.maxNatSize = ConLeche.Cached.maxNatSizeDefault) := ⟨⟨hm1', hview, hmx1⟩⟩
    simp only [KAt, KCells, StoreCells2]
    rw [hS, hB]
    xnormt
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x1.img.us) (by xent) hBw (fun hUl => ?_)
    obtain ⟨rl0, al0⟩ := hUl.unit0 s.regs.rbx.toBitVec (by rw [hbx]; omega)
    by_cases hbig : 2 ^ 64 ≤ v
    ·
      have hi5 := sim_span_big hrep1.1 hview1 hbig
      have hbit1 : x1.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 &&& 2048#32 ≠ 0#32 := by
        rw [hbx]
        intro he
        have h0 := (sim_bit11u _).1 he
        have := hnb ▸ hbig
        omega
      have hgv : genVar (.e (.natLit v)) = true := decide_eq_true hbig
      have hck := hpay.key2 _ _ hnode1 hgv
      have hk4 : u64At x1.img.us (y.a.i + 8) = BitVec.ofNat 64 (limbs v) := hck 0 (Nat.succ_pos _)
      have hl32 : limbs v < 2 ^ 32 := of_decide_eq_true (sim_fits hrep1.1.wf hview1)
      clear hm1 hm1' hview hview1 hmx1 hpay hnode1 hnb hck hgv hmx hH hHl hlq hlo_
      xstep 4
      rotate_left 1
      · exact absurd (by assumption) hbit1
      clear rl0 al0
      obtain ⟨rl8, al8⟩ := hUl.pair s.regs.rbx.toBitVec 32 8 rfl (by rw [hbx]; omega)
      xstep 4
      rotate_left 1
      clear rl8 al8 hUl
      xrun hk stops ["infer_body__ret"]
      rotate_left 1
      ·
        xend
        exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (sim_end_any hm (by xent))
      ·
        xend
        exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (sim_end_any hm (by xent))
      ·
        obtain ⟨hm1', hview, hmx1⟩ := hK.out
        have hb1 : v1 = true := resB_true hres1' (by assumption)
        subst hb1
        have hc : (134217728#64).ult (u64At x1.img.us (s.regs.rbx.toBitVec.toNat + 8) <<< 3) = false := by
          assumption
        rw [hbx, hk4] at hc
        have hle : 8 * limbs v ≤ 134217728 := by
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
            Nat.shiftLeft_eq] at hc
          omega
        have hsz : ¬ ConLeche.Cached.natSizeBytes v > σ1.maxNatSize := by
          rw [sim_big_size hbig, hmx1]
          show ¬ 8 * limbs v > 134217728
          omega
        refine to_ret L W K hk (fun _ h => Or.inl h) (x1.hs.getD 69 0).toNat σ1 x1 φ1
          ⟨hsp, rfl, hkept, h14, h15, sim_h82 (by omega), hentry,
            bm_simple L K hview (by simp [tagOf]) (fun _ => io_natLit hview) (fun _ k => ib_natLitS k hview hm1' hsz (hIH.nat σ1 rfl))
              (fun k => ib_natLit k hview hm1' hsz (hIH.nat σ1 rfl)),
            hIH.liveNat, hrep1, hgeo1, hext1, hφ1', hext1_pk⟩ ?_
        intro m hm
        simp only [RetMem]
        rw [bret_frame_rel hb, ← hsp]
        simp only [bret_FrameS, KCells, StoreCells2]
        rw [hS, hB]
        xsep hm
    ·
      have hsmall : v < 2 ^ 64 := by omega
      have hbit0 : x1.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 &&& 2048#32 = 0#32 := by
        rw [hbx]
        apply (sim_bit11u _).2
        have : ¬ (fld ((x1.img.us.getD y.a.i 0#32).setWidth 64) 11 1 = 1) := fun h => hbig (hnb ▸ h)
        omega
      clear hm1 hm1' hview hview1 hmx1 hpay hnode1 hnb hmx hH hHl hlq hlo_
      xstep 4
      rotate_left 2
      · rename_i h; rw [hbit0] at h; exact absurd h (by decide)
      ·
        xend
        exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (sim_end_any hm (by xent))
      ·
        clear rl0 al0 hUl
        xrun hk stops ["infer_body__ret"]
        obtain ⟨hm1', hview, hmx1⟩ := hK.out
        have hb1 : v1 = true := resB_true hres1' (by assumption)
        subst hb1
        have hsz : ¬ ConLeche.Cached.natSizeBytes v > σ1.maxNatSize := by
          rw [sim_small_size hsmall, hmx1]; decide
        refine to_ret L W K hk (fun _ h => Or.inl h) (x1.hs.getD 69 0).toNat σ1 x1 φ1
          ⟨hsp, rfl, hkept, h14, h15, sim_h82 (by omega), hentry,
            bm_simple L K hview (by simp [tagOf]) (fun _ => io_natLit hview) (fun _ k => ib_natLitS k hview hm1' hsz (hIH.nat σ1 rfl))
              (fun k => ib_natLit k hview hm1' hsz (hIH.nat σ1 rfl)),
            hIH.liveNat, hrep1, hgeo1, hext1, hφ1', hext1_pk⟩ ?_
        intro m hm
        simp only [RetMem]
        rw [bret_frame_rel hb, ← hsp]
        simp only [bret_FrameS, KCells, StoreCells2]
        rw [hS, hB]
        xsep hm

/-- **`infer_body__natlit` meets its interface** (`ArmGoal`; `infer_body__natres` is its tail). -/
theorem natlit_arm {k : Nat} (hk : XInfixAt InferBody.code k) {nd : Nat}
    (hlo_ : (litOkK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "lit_ok")) (hlq : LitOkEq W)
    (hnd : nd + 512 ≤ cStackSlack)
    (hH : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → InferH fe σ.store x.hs)
    (hHl : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → 83 ≤ x.hs.length)
    (hmx : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault)
    (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : Nat) :
    ArmGoal L W K "infer_body__natlit" n y R ra t (.natLit v) := by
  intro s hpre m hm
  exact (acuts W "infer_body__natlit" n y R ra t (.natLit v)).runs_label
    (fun | .arm => natlit_region L W K hk hlo_ hlq hnd hH hHl hmx n y R ra t v) .arm rfl (s := { s with dmem := m })
    hpre hm

end Arms

end ConLecheX86.F2.Prove.F7.Infer.Body.Simple
