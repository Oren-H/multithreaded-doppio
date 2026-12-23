import ConLecheX86.Prove.F7.Infer.ProjBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7.Infer.Body.Proj

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

/-! Helpers of this file (their own namespace: the arm's other files share `Proj`). -/
namespace Main

theorem addr_half {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) + BitVec.ofNat 64 (off % 8) := by
  rw [X86WP.eq_add_of_toNat hk, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

/-- A u32 load at byte `8 q + 4 i` of a word list is `u32At ws q i` (either half of word `q + i / 2`). -/
theorem rd_u32 [XHost] {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} {q i : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hlen : q + i / 2 < ws.length) {ea : BitVec 64}
    (hea : (ea - a).toNat = 8 * q + 4 * i) :
    X86WP.MemRd (Satisfies P) ea .W32 (BitVec.ofNat 32 (u32At ws q i)) := by
  have e8 : (8 * q + 4 * i) / 8 = q + i / 2 := by omega
  have hw : (8 * q + 4 * i) % 8 + Width.W32.bytes ≤ 8 := by show _ + 4 ≤ 8; omega
  have hoff : (8 * q + 4 * i) / 8 < ws.length := by rw [e8]; exact hlen
  have hm : X86WP.MemRd (Satisfies P) ea .W32 (((ws.getD ((8 * q + 4 * i) / 8) 0#64) >>>
      (8 * ((8 * q + 4 * i) % 8))).setWidth Width.W32.bits) := by
    rw [addr_half hea]
    rw [words_cell a ws _ hoff, sepConj_assoc] at h
    rw [← wordOfBytes_bytesW64 _ _ _ hw]
    exact MemRd.of_pts64_at h hw
  have hv : ((ws.getD ((8 * q + 4 * i) / 8) 0#64) >>> (8 * ((8 * q + 4 * i) % 8))).setWidth Width.W32.bits =
      BitVec.ofNat 32 (u32At ws q i) := by
    rw [e8, show 8 * ((8 * q + 4 * i) % 8) = 32 * (i % 2) by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    delta u32At fld
    show (ws.getD (q + i / 2) 0#64).toNat / 2 ^ (32 * (i % 2)) % 2 ^ 32 =
      (ws.getD (q + i / 2) 0#64).toNat / 2 ^ (32 * (i % 2)) % 2 ^ 32 % 2 ^ 32
    rw [Nat.mod_mod]
  rw [← hv]; exact hm

theorem tableAt_body {ws : List (BitVec 64)} {p : Nat} {c : CInfoH} {j : Nat}
    (hj : j < (tableAt ws p c).numFields) : (tableAt ws p c).bodies.getD j 0 = u32At ws (p + 2) j := by
  have hs : j < (Array.ofFn (fun i : Fin (fld (ws.getD p 0) 32 32) => u32At ws (p + 2) i.val)).size := by
    rw [Array.size_ofFn]; exact hj
  show (Array.ofFn (fun i : Fin (fld (ws.getD p 0) 32 32) => u32At ws (p + 2) i.val)).getD j 0 = _
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs, Option.getD_some, Array.getElem_ofFn]

/-- A load fact put into the context (the side-goal solver closes the load's goal with it). -/
theorem wpS_rd_intro [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hrd : X86WP.MemRd (Satisfies P) a w v)
    (h : X86WP.MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := h hrd

/-! ## The model of the arm and the facts of the `inst_lparams` call -/

theorem live_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hl : LiveE st h) : LiveE st' h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  show (st'.viewE? h).isSome
  rw [hx.viewE? hv]; rfl

theorem lls_dec {st : Store} : ∀ (hs : List Handle) (us : List ConLeche.Level), st.decodeLList hs = some us →
    ∀ v ∈ hs, (st.decodeL v).isSome
  | [], _, _, v, hv => absurd hv List.not_mem_nil
  | u :: hs, us, hd, v, hv => by
    have h2 : (ConLecheX86.Model.opt2 List.cons (st.decodeL u) (st.decodeLList hs)).isSome := by
      show (st.decodeLList (u :: hs)).isSome; rw [hd]; rfl
    obtain ⟨h3, h4⟩ := opt2_isSome h2
    rcases List.mem_cons.1 hv with rfl | hm
    · exact h3
    · obtain ⟨us', hus'⟩ := Option.isSome_iff_exists.1 h4
      exact lls_dec hs us' hus' v hm

theorem ls_dec {st : Store} (hwf : st.WF) {us : Handle} {usL : List Handle} (hv : st.viewLs? us = some usL) :
    ∀ v ∈ usL, (st.decodeL v).isSome := by
  obtain ⟨lv, hlv⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeLs_isSome_of_view hwf hv)
  obtain ⟨hs, hhs, -, hd⟩ := ConLecheX86.Link.decodeLs_inv hlv
  rw [hv] at hhs
  cases hhs
  exact lls_dec _ _ hd

theorem add_8_4 (a : BitVec 64) {L : Nat} (_hL : L < 2 ^ 32) :
    a + BitVec.ofNat 64 L * 8#64 + 4#64 = a + BitVec.ofNat 64 (4 * (2 * L + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

theorem cnt_val {ews : List (BitVec 64)} {L : Nat} {lps : List Handle} (hL : L < 2 ^ 32)
    (hLc : u32At ews L 0 = lps.length) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ews.getD ((BitVec.ofNat 64 L * 8#64).toNat / 8) 0#64))).toNat =
      lps.length := by
  have e1 : (BitVec.ofNat 64 L * 8#64).toNat / 8 = L := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  rw [e1]
  have hl : u32At ews L 0 = (ews.getD L 0#64).toNat % 2 ^ 32 := by
    delta u32At fld
    simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    rfl
  simp only [BitVec.toNat_setWidth]
  omega

theorem u32At_val (ws : List (BitVec 64)) (q i : Nat) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At ws q i))).toNat = u32At ws q i := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have : u32At ws q i < 2 ^ 32 := by delta u32At fld; exact Nat.mod_lt _ (by decide)
  omega

theorem locals_dead [XHost] (sp a b c d e : BitVec 64) (X : SepProp) :
    ((sp + 32#64) ↦₆₄ a ∗ (sp + 24#64) ↦₆₄ b ∗ (sp + 16#64) ↦₆₄ c ∗ (sp + 8#64) ↦₆₄ d ∗ sp ↦₆₄ e ∗ X) ⊢
      (memRegion (sp + 32#64) 8 ∗ memRegion (sp + 24#64) 8 ∗ memRegion (sp + 16#64) 8 ∗
        memRegion (sp + 8#64) 8 ∗ memRegion sp 8 ∗ X) :=
  sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))

end Main

open Main

section Proof

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

end Proof

end ConLecheX86.Prove.F7.Infer.Body.Proj
