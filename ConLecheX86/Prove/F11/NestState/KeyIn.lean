import ConLecheX86.Prove.F11.NestState.KeyInCuts
import ConLecheX86.Prove.F11.NestState.KeyInDs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.Prove.F11.NestSt.KeyIn

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt
open ConLecheX86.Prove.F11.Nest (KeyRO KChain)
open ConLecheX86.Prove.F11.NestState.Code (code)

variable [XHost]

/-! ## Opening the views (entailments, then the memory) -/

omit [XHost] in
theorem add8_8 (a : BitVec 64) : a + 8#64 + 8#64 = a + 16#64 := by rw [BitVec.add_assoc]; rfl

omit [XHost] in
theorem add8_16 (a : BitVec 64) : a + 8#64 + 16#64 = a + 24#64 := by rw [BitVec.add_assoc]; rfl

/-- The facts of an opened KEY at `A` standing for `k`. -/
def KOK (A : BitVec 64) (k : NestKey) (g : KV) : Prop := g.Facts k ∧ RdOK A 24 ∧ RdOK g.w1 (4 * g.vs.length)

/-- **A KEY opened**: its three words and its ds cells. -/
theorem key_open (A : BitVec 64) (k : NestKey) :
    KeyRO A k ⊢ ∃∗ g : KV, ⌜KOK A k g⌝ ∗ ((A ↦₆₄ᵣ g.w0) ∗ ((A + 8#64) ↦₆₄ᵣ g.w1) ∗
      ((A + 16#64) ↦₆₄ᵣ g.w2) ∗ (g.w1 ↦₃₂ᵣ* g.vs)) := by
  unfold KeyRO HsRO
  refine X86WP.Heap.Entails.sepExists_elim fun kw => X86WP.Heap.Entails.pure_left fun ⟨hl, hc, hv, hn, hrd⟩ => ?_
  rw [sepConj_sepExists]
  refine X86WP.Heap.Entails.sepExists_elim fun vs => ?_
  rw [sepConj_pure_left_comm]
  refine X86WP.Heap.Entails.pure_left fun ⟨hvs, hrdv⟩ => ?_
  match kw, hl with
  | [w0, w1, w2], _ =>
    refine X86WP.Heap.Entails.sepExists_right ⟨w0, w1, w2, vs⟩ (X86WP.Heap.Entails.pure_right ?_ ?_)
    · refine ⟨⟨hc, hv, ?_, hvs⟩, hrd, hrdv⟩
      · simpa using hn
    · simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, add8_8, List.getD_cons_succ, List.getD_cons_zero]
      xent

/-- **A cell of the chain opened**: its next cell, its KEY's words and ds cells, and the rest of the chain. -/
theorem cell_open (h : BitVec 64) (k' : NestKey) (post' : List NestKey) :
    KChain h (k' :: post') ⊢ ∃∗ cv : CV, ⌜h ≠ 0#64 ∧ RdOK h 32 ∧ KOK (h + 8#64) k' cv.key⌝ ∗
      (((h ↦₆₄ᵣ cv.nx) ∗ ((h + 8#64) ↦₆₄ᵣ cv.key.w0) ∗ ((h + 16#64) ↦₆₄ᵣ cv.key.w1) ∗
        ((h + 24#64) ↦₆₄ᵣ cv.key.w2) ∗ (cv.key.w1 ↦₃₂ᵣ* cv.key.vs)) ∗ KChain cv.nx post') := by
  simp only [KChain]
  refine X86WP.Heap.Entails.sepExists_elim fun nx => X86WP.Heap.Entails.pure_left fun ⟨hnz, hrd⟩ => ?_
  refine X86WP.Heap.Entails.trans (sepConj_mono_right (sepConj_mono_left (key_open _ _))) ?_
  rw [sepExists_sepConj, sepConj_sepExists]
  refine X86WP.Heap.Entails.sepExists_elim fun g => ?_
  rw [sepConj_assoc, sepConj_pure_left_comm]
  refine X86WP.Heap.Entails.pure_left fun hg => ?_
  refine X86WP.Heap.Entails.sepExists_right ⟨nx, g⟩ (X86WP.Heap.Entails.pure_right ⟨hnz, hrd, hg⟩ ?_)
  simp only [add8_8, add8_16]
  xent

omit [XHost] in
/-- Floating an opened view out of the right of a `∗`. -/
theorem float_r {α : Type} {φ : α → Prop} {C : α → SepProp} {X : SepProp} (Y : SepProp)
    (hX : X ⊢ ∃∗ a, ⌜φ a⌝ ∗ C a) : Y ∗ X ⊢ ∃∗ a, ⌜φ a⌝ ∗ (Y ∗ C a) := by
  refine X86WP.Heap.Entails.trans (sepConj_mono_right hX) ?_
  rw [sepConj_sepExists]
  refine X86WP.Heap.Entails.sepExists_elim fun a => X86WP.Heap.Entails.sepExists_right a ?_
  rw [sepConj_pure_left_comm]
  exact X86WP.Heap.Entails.refl _

omit [XHost] in
/-- Floating an opened view out of the left of a `∗`. -/
theorem float_l {α : Type} {φ : α → Prop} {C : α → SepProp} {X : SepProp} (Y : SepProp)
    (hX : X ⊢ ∃∗ a, ⌜φ a⌝ ∗ C a) : X ∗ Y ⊢ ∃∗ a, ⌜φ a⌝ ∗ (C a ∗ Y) := by
  refine X86WP.Heap.Entails.trans (sepConj_mono_left hX) ?_
  rw [sepExists_sepConj]
  refine X86WP.Heap.Entails.sepExists_elim fun a => X86WP.Heap.Entails.sepExists_right a ?_
  rw [sepConj_assoc]
  exact X86WP.Heap.Entails.refl _

omit [XHost] in
/-- An opened view in a memory: its ghost and its facts. -/
theorem sat_open {α : Type} {φ : α → Prop} {C : α → SepProp} {P : SepProp} {m : Mem 64}
    (hm : m ⊨ P) (h : P ⊢ ∃∗ a, ⌜φ a⌝ ∗ C a) : ∃ a, φ a ∧ m ⊨ C a := by
  obtain ⟨hp, hh, hk⟩ := hm
  obtain ⟨a, ha⟩ := h hp hh
  have ha : (⌜φ a⌝ ∗ C a).holds hp := ha
  rw [pure_sepConj] at ha
  exact ⟨a, ha.1, hp, ha.2, hk⟩

/-- The walker's cell at the cut `cell`, opened. -/
theorem open_cell {A F : SepProp} {h : BitVec 64} {k' : NestKey} {post' : List NestKey} {m : Mem 64}
    (hm : m ⊨ A ∗ (KChain h (k' :: post') ∗ F)) :
    ∃ cv : CV, (h ≠ 0#64 ∧ RdOK h 32 ∧ KOK (h + 8#64) k' cv.key) ∧
      m ⊨ A ∗ ((((h ↦₆₄ᵣ cv.nx) ∗ ((h + 8#64) ↦₆₄ᵣ cv.key.w0) ∗ ((h + 16#64) ↦₆₄ᵣ cv.key.w1) ∗
        ((h + 24#64) ↦₆₄ᵣ cv.key.w2) ∗ (cv.key.w1 ↦₃₂ᵣ* cv.key.vs)) ∗ KChain cv.nx post') ∗ F) :=
  sat_open hm (float_r A (float_l F (cell_open h k' post')))

/-- The walker's chain at the cut `cell` is empty: `rdi = 0`. -/
theorem open_nil {A F : SepProp} {h : BitVec 64} {m : Mem 64}
    (hm : m ⊨ A ∗ (KChain h [] ∗ F)) : ∃ _ : Unit, h = 0#64 ∧ m ⊨ A ∗ F := by
  have e : KChain h [] = ⌜h = 0#64⌝ := by simp only [KChain]
  rw [e] at hm
  have := sat_open (α := Unit) (φ := fun _ => h = 0#64) (C := fun _ => A ∗ F) hm
    (by
      rw [sepConj_pure_left_comm]
      exact X86WP.Heap.Entails.sepExists_right () (X86WP.Heap.Entails.refl _))
  obtain ⟨_, h1, h2⟩ := this
  exact ⟨(), h1, h2⟩

/-! ## Returns and words -/

/-- `ki_ret` with the empty region of the reservation `0` left out. -/
theorem ki_ret0 {x : KIArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = if x.ks.contains x.k then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KChain x.c x.ks ∗ KeyRO x.K x.k) ∗ R)) :
    keyInC.Outcome 0 x R ra t ⟨st, ra⟩ :=
  ki_ret hrsp hdf hsaved hkept hres (by rw [memRegion_zero, emp_sepConj]; exact hm)

omit [XHost] in
theorem U_ge : 2 ≤ U := Nat.le_add_left 2 (2 ^ 32)

omit [XHost] in
theorem sw32 (v : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 v) = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := v.isLt
  omega

/-- At the entry: the chain and K held twice, K's walked copy opened at `rsi`, the chain's walked copy at `rdi`. -/
theorem entry_open {A R : SepProp} {x : KIArgs} {c K : BitVec 64} {m : Mem 64}
    (hm : m ⊨ A ∗ ((KChain x.c x.ks ∗ KeyRO x.K x.k) ∗ R)) (hc : c = x.c) (hK : K = x.K) :
    ∃ g : KV, KOK x.K x.k g ∧
      m ⊨ A ∗ (((K ↦₆₄ᵣ g.w0) ∗ ((K + 8#64) ↦₆₄ᵣ g.w1) ∗ ((K + 16#64) ↦₆₄ᵣ g.w2) ∗ (g.w1 ↦₃₂ᵣ* g.vs)) ∗
        (KChain c x.ks ∗ ((KChain x.c x.ks ∗ KeyRO x.K x.k) ∗ R))) := by
  subst hc hK
  have hm1 := SepProp.Satisfies.mono
    (sepConj_mono_right (sepConj_mono_left (keyIn_dup x.c x.K x.ks x.k))) hm
  have hm2 : m ⊨ A ∗ (KeyRO x.K x.k ∗ (KChain x.c x.ks ∗ ((KChain x.c x.ks ∗ KeyRO x.K x.k) ∗ R))) := by
    xsep hm1
  exact sat_open hm2 (float_r A (float_l _ (key_open x.K x.k)))

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : KIArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (keyInC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi⟩, hrS⟩ := hpre
  refine wpS_open (fun m hm => entry_open hm hdi hsi) ?_
  intro g hg
  obtain ⟨hgf, hrK, hrv⟩ := hg
  have hrK' : RdOK s.regs.rsi.toBitVec 24 := by rw [hsi]; exact hrK
  xrun hk
  xcut (.cell g [] x.ks)
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS, hsi, hrK'⟩, ⟨rfl, rfl, rfl⟩, hgf, hrv, rfl, rfl⟩
  · xsep hm
  · rw [Nat.mul_succ]; have := U_ge; omega

theorem r_cell {k : Nat} (hk : XInfixAt code k) (x : KIArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : KV) (pre post : List NestKey) :
    (cuts x R ra t).Region (keyInC.Outcome 0 x R ra t) (.cell g pre post) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrS, hsi, hrK⟩, ⟨h8, h9, h10⟩, hg, hrv, hks, hpre⟩ := hpre
  cases post with
  | nil =>
    refine wpS_open (fun m hm => open_nil hm) ?_
    intro _ hz
    xrun hk
    xend
    rw [hsp] at hm
    refine ki_ret0 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ (sat_keep hm (by xent))
    show (0#64 : BitVec 64) = _
    simp [hks, hpre]
  | cons k' post' =>
    refine wpS_open (fun m hm => open_cell hm) ?_
    intro cv hcv
    obtain ⟨hnz, hrc, ⟨hcf, hrc8, hrcv⟩⟩ := hcv
    obtain ⟨gc, gl, gn, gv⟩ := hg
    obtain ⟨cc, cl, cn, cvv⟩ := hcf
    have hlg : g.vs.length = x.k.ds.length := by rw [← gv, List.length_map]
    have hlc : cv.key.vs.length = k'.ds.length := by rw [← cvv, List.length_map]
    have hg32 : g.vs.length < 2 ^ 32 := by rw [hlg, ← gn]; exact BitVec.isLt _
    xrun hk
    ·
      have e0 : BitVec.setWidth 32 cv.key.w0 = BitVec.setWidth 32 s.regs.r8.toBitVec := by assumption
      have e1 : BitVec.setWidth 32 (cv.key.w0 >>> 32) = BitVec.setWidth 32 s.regs.r9.toBitVec := by assumption
      have e2 : BitVec.setWidth 32 cv.key.w2 = BitVec.setWidth 32 s.regs.r10.toBitVec := by assumption
      rw [h8, sw32] at e0
      rw [h9, sw32] at e1
      rw [h10, sw32] at e2
      xcut (.ds g pre k' post' cv)
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hrS, hsi, hrK⟩, ⟨h8, h9, h10⟩, ⟨gc, gl, gn, gv⟩, ⟨cc, cl, cn, cvv⟩,
          hrv, hrc, hrcv, hnz, rfl, rfl, hks, hpre, ?_, ?_, ?_, Nat.zero_le _, by simp⟩
        · rw [← cc, ← gc, e0]
        · rw [← cl, ← gl, e1]
        · rw [hlc, hlg, ← cn, ← gn, e2]
      · xsep hm
      · simp only [U, List.length_cons]; omega
    ·
      have e0 : (BitVec.setWidth 32 cv.key.w0 == BitVec.setWidth 32 s.regs.r8.toBitVec) = false := by assumption
      rw [h8, sw32] at e0
      have hne : ¬ NkEq k' x.k := fun h => by
        have : BitVec.setWidth 32 cv.key.w0 = BitVec.setWidth 32 g.w0 := BitVec.eq_of_toNat_eq (by rw [cc, gc, h.1])
        simp [this] at e0
      xcut (.cell g (pre ++ [k']) post')
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS, hsi, hrK⟩, ⟨h8, h9, h10⟩, ⟨gc, gl, gn, gv⟩, hrv, by rw [hks]; simp,
          contains_snoc_false hpre hne⟩
      · exact sat_keep hm (by xent)
      · simp only [List.length_cons, Nat.mul_succ]; have := U_ge; omega
    ·
      have e1 : (BitVec.setWidth 32 (cv.key.w0 >>> 32) == BitVec.setWidth 32 s.regs.r9.toBitVec) = false := by
        assumption
      rw [h9, sw32] at e1
      have hne : ¬ NkEq k' x.k := fun h => by
        have : BitVec.setWidth 32 (cv.key.w0 >>> 32) = BitVec.setWidth 32 (g.w0 >>> 32) :=
          BitVec.eq_of_toNat_eq (by rw [cl, gl, h.2.1])
        simp [this] at e1
      xcut (.cell g (pre ++ [k']) post')
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS, hsi, hrK⟩, ⟨h8, h9, h10⟩, ⟨gc, gl, gn, gv⟩, hrv, by rw [hks]; simp,
          contains_snoc_false hpre hne⟩
      · exact sat_keep hm (by xent)
      · simp only [List.length_cons, Nat.mul_succ]; have := U_ge; omega
    ·
      have e2 : (BitVec.setWidth 32 cv.key.w2 == BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by assumption
      rw [h10, sw32] at e2
      have hne : ¬ NkEq k' x.k := fun h => by
        have : BitVec.setWidth 32 cv.key.w2 = BitVec.setWidth 32 g.w2 :=
          BitVec.eq_of_toNat_eq (by rw [cn, gn, h.2.2])
        simp [this] at e2
      xcut (.cell g (pre ++ [k']) post')
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS, hsi, hrK⟩, ⟨h8, h9, h10⟩, ⟨gc, gl, gn, gv⟩, hrv, by rw [hks]; simp,
          contains_snoc_false hpre hne⟩
      · exact sat_keep hm (by xent)
      · simp only [List.length_cons, Nat.mul_succ]; have := U_ge; omega

end ConLecheX86.Prove.F11.NestSt.KeyIn

namespace ConLecheX86.Prove.F11.NestSt

open ConLecheX86.Prove.F11.NestSt.KeyIn

variable [XHost]

/-- **`ib_key_in` meets `keyInC`** on every host that holds the file's code, at every placement `k`. -/
theorem ib_key_in_meets {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.NestState.Code.code k) :
    keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in") := by
  intro x R ra t hcall hargs _ hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .cell g pre post => r_cell hk x R ra t g pre post
         | .ds g pre k' post' cv => r_ds hk x R ra t g pre k' post' cv)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.Prove.F11.NestSt
