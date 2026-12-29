import ConLecheX86.F2.Compose.FrPost.AreasZero
import ConLecheX86.F2.Walk.Support
import ConLecheX86.Isa.Loose

/-!
# The zero areas lie above the state block's first words

The junction of the release's two entries says that a list of areas holds zeros (`AreasZ`). Each of them begins at 2568 or higher in
the work region. So the words at 1200 and 2560, which `rg_cl_fold` writes, belong to none.
-/

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.Prove.F0.Layout (zeroAreas at')
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full small)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf)
open ConLecheX86.F2.Compose.FrPost.AreasZero
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj)
open Kraken.X64
open ConLecheX86.F2.Model.Layout hiding W_WSC C_WSC_BYTES W_LLQ C_LLQ_BYTES
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at' nb words64_zero zbytes_add zeroAreas_append)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full small fixedAreas T1B_BYTES)
open ConLecheX86.F2.Prove.F0.LayoutM (lgT1M lgT2M)
open ConLecheX86.Hand.Prove.F0.MemoLayout (lgInstM)
open ConLecheX86.Hand.Prove.F0.CellsLayout (W_WSC C_WSC_BYTES W_LLQ C_LLQ_BYTES W_LVCNT C_LVCNT_BYTES W_FMASK C_FMASK_BYTES W_CTX_SER)
open ConLecheX86.Isa

namespace Doppio.Par.EntryR

/-- An area above the block's words that does not wrap. -/
def Above (p : Nat × Nat) : Prop := 2568 ≤ p.1 ∧ p.1 + p.2 ≤ 2 ^ 63

/-- The areas but for the two whose size depends on the file. -/
def restAreas (M : LMap) : List (Nat × Nat) :=
  [(2490368, 151552), (W_LVCNT, C_LVCNT_BYTES), (W_FMASK, C_FMASK_BYTES), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (W_WSC, C_WSC_BYTES),
   (W_CTX_SER, 1572864), (56623104, 1081344), (56098816, 524288), (M.x2, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_PBYTES), (ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES), (W_OVLREC, C_OVLREC), (W_PN, C_PN), (276824064, 58720256), (W_LLQ, C_LLQ_BYTES),
   (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog), (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.ib, M.cIb), (M.env, M.cEnv),
   (M.pair, 32 * 2 ^ M.pairMaxLog), (M.xmap, 8 * 2 ^ M.xmapMaxLog), (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG),
   (M.ask, ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES), (M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES), (M.pair2, ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES),
   (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.lbv, C_LBV_BYTES), (M.arena - T1B_BYTES, T1B_BYTES), (58265664, 262208)]

instance (p : Nat × Nat) : Decidable (Above p) := inferInstanceAs (Decidable (_ ∧ _))

theorem areas_above {M : LMap} (h1 : M.t1mMaxLog ≤ 40) (h2 : M.t2mMaxLog ≤ 40) (h3 : 2568 ≤ M.inst ∧ M.inst ≤ 2 ^ 60) (h4 : 2568 ≤ M.t1m ∧ M.t1m ≤ 2 ^ 60) (h5 : 2568 ≤ M.t2m ∧ M.t2m ≤ 2 ^ 60)
    (h : ∀ p ∈ restAreas M, Above p) (inl : Nat) : ∀ p ∈ zeroList M inl, Above p := by
  have e1 : ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl ≤ M.t1mMaxLog := by
    simp only [ConLecheX86.F2.Prove.F0.LayoutM.lgT1M, ConLecheX86.Prove.F0.Layout.logOf]; exact Nat.min_le_right _ _
  have e2 : ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl ≤ M.t2mMaxLog := by
    simp only [ConLecheX86.F2.Prove.F0.LayoutM.lgT2M, ConLecheX86.Prove.F0.Layout.logOf]; exact Nat.min_le_right _ _
  have e3 : ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM M inl ≤ 40 := Nat.le_trans (ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_le M inl) (by decide)
  have p : ∀ {x : Nat}, x ≤ 40 → 2 ^ x ≤ 2 ^ 40 := fun h => Nat.pow_le_pow_right (by decide) h
  have q1 := p (Nat.le_trans e1 h1)
  have q2 := p (Nat.le_trans e2 h2)
  have q3 := p e3
  intro r hr
  unfold zeroList at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨h3.1, by show M.inst + 8 * (_ + _) ≤ _; lia⟩
  suffices H : ∀ p ∈ tableAreas M inl, Above p from H _ hr
  clear hr
  have t1 : Above (M.t1m, 8 * 2 ^ ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl) := ⟨h4.1, by dsimp only; lia⟩
  have t2 : Above (M.t2m, 8 * 2 ^ ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl) := ⟨h5.1, by dsimp only; lia⟩
  unfold restAreas at h
  unfold tableAreas
  simp only [List.forall_mem_cons] at h ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a31, a32, -⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, t1, t2, a31, a32, fun _ => nofun⟩

set_option maxRecDepth 20000 in
theorem zeroList_above (a : CallArgs) : ∀ p ∈ zeroList (mapOf a) a.b.size, Above p := by
  unfold mapOf ConLecheX86.F2.Prove.F0.LayoutMap.ofL
  split
  · exact areas_above (M := full) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) _
  · exact areas_above (M := small (Lof a)) (by decide : (small 0).t1mMaxLog ≤ 40) (by decide : (small 0).t2mMaxLog ≤ 40) (by decide : 2568 ≤ (small 0).inst ∧ (small 0).inst ≤ 2 ^ 60)
      (by decide : 2568 ≤ (small 0).t1m ∧ (small 0).t1m ≤ 2 ^ 60) (by decide : 2568 ≤ (small 0).t2m ∧ (small 0).t2m ≤ 2 ^ 60)
      (by unfold restAreas small; dsimp only; decide +kernel) _

theorem supp_zeroAreas (W : BitVec 64) : ∀ l : List (Nat × Nat), (∀ p ∈ l, Above p) →
    Supp (fun x c => (∃ b, c = .rw b) ∧ 2568 ≤ (x - W).toNat) (zeroAreas W l)
  | [], _ => by rintro h rfl; exact ⟨fun _ _ => nofun, fun _ => rfl⟩
  | (o, n) :: l, h => by
    unfold zeroAreas
    refine supp_sepConj ?_ (supp_zeroAreas W l fun p hp => h p (List.mem_cons_of_mem _ hp))
    obtain ⟨h1, h2⟩ := h (o, n) List.mem_cons_self
    dsimp only at h1 h2
    intro g hg
    obtain ⟨k1, k2, k3⟩ := Loose.owns_bytes (at' W o) (List.replicate n 0) g hg
    rw [List.length_replicate] at k1
    refine ⟨fun x c hc => ?_, k3⟩
    have hx := (k1 x).mpr (by rw [hc]; exact Option.some_ne_none _)
    refine ⟨?_, ?_⟩
    · cases c with
      | rw b => exact ⟨b, rfl⟩
      | ro b => exact absurd hc (k2 x b)
    · unfold InRegion at hx
      unfold at' at hx
      have e : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
      have hd : x - W = (x - (W + BitVec.ofNat 64 o)) + BitVec.ofNat 64 o := by
        rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
      rw [hd, BitVec.toNat_add, e, Nat.mod_eq_of_lt (by lia)]
      lia

/-- **The zero areas have no cell below 2568.** -/
theorem areas_supp (a : CallArgs) : Supp (fun x c => (∃ b, c = .rw b) ∧ 2568 ≤ (x - Wof a).toNat) (AreasZ a) :=
  supp_zeroAreas _ _ (zeroList_above a)

end Doppio.Par.EntryR

#print axioms Doppio.Par.EntryR.areas_supp
