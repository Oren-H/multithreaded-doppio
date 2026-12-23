import ConLecheX86.Prove.F7.Infer.Sig
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.M3b.Runs
import ConLecheX86.M1.LinkIntern

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7.Infer.Body.LetIO

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem low32_ne0 {v : BitVec 64} (h : v.toNat = 0) (h0 : (BitVec.setWidth 32 v == 0#32) = false) : False := by
  have hv : v = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
  subst hv
  simp at h0

/-! ## Store facts -/

section Facts
variable {st : Store} {img : StoreImg}

theorem natLT {a b : Nat} (h : a < b) : a < b := h

/-- A handle that decodes as an expression is a live expression node. -/
theorem live_of_decodeE {c : Handle} {E : ConLeche.Expr} (hd : st.decodeE c = some E) : LiveE st c := by
  show (st.viewE? c).isSome = true
  have hd' := hd
  rw [Store.decodeE.eq_def] at hd'
  cases hvb : st.viewE? c with
  | none =>
    rw [hvb] at hd'
    have h0 : (none : Option ConLeche.Expr) = some E := hd'
    cases h0
  | some _ => rfl

/-- A handle that decodes as a level is a live level node. -/
theorem liveL_of_decodeL {c : Handle} {U : ConLeche.Level} (hd : st.decodeL c = some U) : LiveL st c := by
  show (st.viewL? c).isSome = true
  have hd' := hd
  rw [Store.decodeL.eq_def] at hd'
  cases hvb : st.viewL? c with
  | none =>
    rw [hvb] at hd'
    have h0 : (none : Option ConLeche.Level) = some U := hd'
    cases h0
  | some _ => rfl

/-- The children of a live `letE` node: below it, live expression nodes. -/
theorem let_kids (hwf : st.WF) {h ty v b : Nat} (hv : st.viewE? h = some (.letE ty v b)) :
    ty < h ∧ v < h ∧ b < h ∧ LiveE st ty ∧ LiveE st v ∧ LiveE st b := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨et, ev, eb, -, -, -, rfl⟩ := ConLecheX86.Link.opt3_eq_some.1 hE'
  obtain ⟨ty', v', b', hv', h1, h2, h3, hd1, hd2, hd3⟩ := ConLecheX86.Link.decodeE_letE_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨h1, h2, h3, live_of_decodeE hd1, live_of_decodeE hd2, live_of_decodeE hd3⟩

/-- The children of a live `forallE` node. -/
theorem pi_kids (hwf : st.WF) {h ty b : Nat} (hv : st.viewE? h = some (.forallE ty b)) :
    ty < h ∧ b < h ∧ LiveE st ty ∧ LiveE st b := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨et, eb, -, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨ty', b', hv', h1, h2, hd1, hd2⟩ := ConLecheX86.Link.decodeE_forallE_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨h1, h2, live_of_decodeE hd1, live_of_decodeE hd2⟩

/-- The children of a live `lam` node. -/
theorem lam_kids (hwf : st.WF) {h ty b : Nat} (hv : st.viewE? h = some (.lam ty b)) :
    ty < h ∧ b < h ∧ LiveE st ty ∧ LiveE st b := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨et, eb, -, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨ty', b', hv', h1, h2, hd1, hd2⟩ := ConLecheX86.Link.decodeE_lam_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨h1, h2, live_of_decodeE hd1, live_of_decodeE hd2⟩

/-- The level of a live `sort` node: below it, a live level node. -/
theorem sort_kid (hwf : st.WF) {h u : Nat} (hv : st.viewE? h = some (.sort u)) : u < h ∧ LiveL st u := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨U, -, rfl⟩ := Option.map_eq_some_iff.1 hE'
  obtain ⟨u', hv', h1, hd1⟩ := ConLecheX86.Link.decodeE_sort_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨h1, liveL_of_decodeL hd1⟩

end Facts

section Model
variable {k : KnotH} {fe : EnvV} {d : Nat} {i : Handle}

theorem ensureSort_run {σ1 σ2 : RState} {tty w u : Handle} (h2 : k.whnf d tty σ1 = .ok (w, σ2))
    (h2v : σ2.store.viewE? w = some (.sort u)) : ensureSortH k d tty σ1 = .ok (u, σ2) := by
  delta ensureSortH
  rw [F7.RM.bind_ok h2, F7.RM.bind_ok (ConLecheX86.Link.viewE_ok.2 ⟨h2v, rfl⟩)]
  rfl

end Model

/-! ## The fields the arms read, in the normaliser's form -/

/-- `testl %r13d, %r13d` found zero while `r13 = 1`: impossible. -/
theorem low32_one {v : BitVec 64} (h : v.toNat = 1) (h0 : BitVec.setWidth 32 v = 0#32) : False := by
  have := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h] at this
  omega

theorem bool_lt32 (f : Bool) : f.toNat < 2 ^ 32 := by cases f <;> decide

/-- `leaq 1(%r12)`: the depth plus one (the depth below `2^32`: the fresh `fvar d` fitted). -/
theorem add1_val {r : BitVec 64} {d : Nat} (h : r.toNat = d) (hd : d < 2 ^ 32) : (r + 1#64).toNat = d + 1 := by
  rw [BitVec.toNat_add, h]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem liveL_ext {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : LiveL st h) : LiveL st' h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  show (st'.viewL? h).isSome = true
  rw [hx.viewL? hv]
  rfl

theorem liveL_lt32 {st : Store} {h : Handle} (hwf : st.WF) (hl : LiveL st h) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  exact (handle_bounds hwf (ConLecheX86.Link.node?_of_viewL hv)).2

/-- The five cells of `BFrame` (the return cell and the four saved registers). -/
def Cells5 (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec)

def abs1H_eq : Prop := ∀ (e : Handle) (d : Nat) (σ σ' : RState) (r : Handle),
  ConLecheX86.Model.M3c.abs1H e d σ = .ok (r, σ') → abstract1H e d 0 σ = .ok (r, σ')

/-! ## The stack facts every call of an arm needs -/

/-- From the frame of `infer_body` (`rsp = t.rsp - 88`) and the entry's stack facts: `rsp` as a number, the room
below it, the stack area below the return cell of a call, the alignment at a call. -/
theorem stack_facts [XHost] {t s : MachineData} {lo lim : BitVec 64}
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64) (hlim : lim.toNat ≤ t.regs.rsp.toBitVec.toNat)
    (hslack : lo.toNat + cStackSlack ≤ lim.toNat) (harea : StackArea lo t.regs.rsp.toBitVec)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) :
    s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 ∧
      lo.toNat + cStackSlack ≤ s.regs.rsp.toBitVec.toNat + 88 ∧
      StackArea lo (s.regs.rsp.toBitVec - 8#64) ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 := by
  have hcs : cStackSlack = 1048576 := rfl
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hsn, by omega, ?_, by omega⟩
  have h := harea.below (n := 96) (by omega)
  rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at h

section
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

section PiGoals
variable {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (KView.withEnv W) K n)
    {nf ni nl ns : Nat} (hnf : nf + 512 ≤ cStackSlack) (hni : ni + 512 ≤ cStackSlack)
    (hnl : nl + 512 ≤ cStackSlack) (hns : ns + 512 ≤ cStackSlack)
    (hFV : (mkFVarK (KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hI1 : (inst1K (KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hLI : (mkLIMaxK (KView.withEnv W) nl).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (hMS : (mkSortK (KView.withEnv W) ns).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
include hk hKM hnf hni hnl hns hFV hI1 hLI hMS

end PiGoals

section LamGoals
variable {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (KView.withEnv W) K n)
    {nf ni na np : Nat} (hnf : nf + 512 ≤ cStackSlack) (hni : ni + 512 ≤ cStackSlack)
    (hna : na + 512 ≤ cStackSlack) (hnp : np + 512 ≤ cStackSlack)
    (hFV : (mkFVarK (KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hI1 : (inst1K (KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hAB : (abs1K (KView.withEnv W) na).Meets 0 (Kraken.Labels.label! "abs1"))
    (hMP : (mkPiK (KView.withEnv W) np).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (habs : abs1H_eq)
include hk hKM hnf hni hna hnp hFV hI1 hAB hMP habs

end LamGoals

end

end ConLecheX86.Prove.F7.Infer.Body.LetIO
