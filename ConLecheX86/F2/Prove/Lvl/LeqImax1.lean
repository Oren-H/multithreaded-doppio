import ConLecheX86.Prove.Lvl.LeqImax1
import ConLecheX86.F2.Prove.Lvl.LeqExit
import ConLecheX86.F2.Prove.Lvl.LeqFacts
import ConLecheX86.F2.Prove.Lvl.LeqR1Keep
import ConLecheX86.F2.Prove.Lvl.LeqR1Steps
import ConLecheX86.F2.Prove.Lvl.LvlIntern
import ConLecheX86.F2.Prove.Lvl.LCall
import ConLecheX86.F2.Store.Link2WF2
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode)
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.LeqModel

namespace ConLecheX86.F2.Prove.Lvl.Leq

open ConLecheX86.Hand.Prove.Lvl.LeqLlq (HasLlq)

namespace Imax1

open ConLecheX86.Prove.Lvl.Leq.Imax1 (kids_imax view_of_isSome tagOf_lt tag32_ne tag8_ne eax_tag tag19 i1stops)

theorem isParam_of {σ : RState} {vl : NodeL}
    (h1 : ∀ u v n, vl = NodeL.imax u v → rc σ vl = some (NodeL.param n) → False) : isParam (rc σ vl) = false := by
  cases vl with
  | imax a b =>
    cases hb : rc σ (.imax a b) with
    | none => rfl
    | some w =>
      cases w with
      | param p => exact (h1 a b p rfl hb).elim
      | _ => rfl
  | _ => rfl

theorem taken_of {σ : RState} {vl : NodeL}
    (h1 : ∀ u v n, vl = NodeL.imax u v → rc σ vl = some (NodeL.param n) → False)
    (h3 : ∀ u v u' v', vl = NodeL.imax u v → rc σ vl = some (NodeL.imax u' v') → False)
    (h4 : ∀ u v u' v', vl = NodeL.imax u v → rc σ vl = some (NodeL.max u' v') → False) :
    taken (rc σ vl) = false := by
  cases vl with
  | imax a b =>
    cases hb : rc σ (.imax a b) with
    | none => rfl
    | some w =>
      cases w with
      | param p => exact (h1 a b p rfl hb).elim
      | imax c d => exact (h3 a b c d rfl hb).elim
      | max c d => exact (h4 a b c d rfl hb).elim
      | _ => rfl
  | _ => rfl

theorem icase_c1 {σ : RState} {vl vr : NodeL} (h : icase σ vl vr = .c1) :
    ∃ a q p, vl = .imax a q ∧ σ.store.viewL? q = some (.param p) := by
  unfold icase at h
  split at h
  · rename_i u v n heq
    exact ⟨u, v, n, rfl, heq⟩
  all_goals simp at h

theorem icase_c2 {σ : RState} {vl vr : NodeL} (h : icase σ vl vr = .c2) :
    isParam (rc σ vl) = false ∧ ∃ x q p, vr = .imax x q ∧ σ.store.viewL? q = some (.param p) := by
  unfold icase at h
  split at h
  all_goals try simp at h
  rename_i u v n h1 heq
  exact ⟨isParam_of h1, u, v, n, rfl, heq⟩

theorem icase_c3 {σ : RState} {vl vr : NodeL} (h : icase σ vl vr = .c3) :
    isParam (rc σ vr) = false ∧ ∃ a b x y, vl = .imax a b ∧ σ.store.viewL? b = some (.imax x y) := by
  unfold icase at h
  split at h
  all_goals try simp at h
  rename_i a b x y heq h2
  exact ⟨isParam_of h2, a, b, x, y, rfl, heq⟩

theorem icase_c5 {σ : RState} {vl vr : NodeL} (h : icase σ vl vr = .c5) :
    taken (rc σ vl) = false ∧ ∃ x k j kk, vr = .imax x k ∧ σ.store.viewL? k = some (.imax j kk) := by
  unfold icase at h
  split at h
  all_goals try simp at h
  rename_i a b x y h1 h3 h4 heq
  exact ⟨taken_of h1 h3 h4, a, b, x, y, rfl, heq⟩

theorem icase_cn {σ : RState} {vl vr : NodeL} (h : icase σ vl vr = .cn) :
    taken (rc σ vl) = false ∧ taken (rc σ vr) = false := by
  unfold icase at h
  split at h
  all_goals try simp at h
  rename_i h1 h3 h4 g1 g3 g4
  exact ⟨taken_of h1 h3 h4, taken_of g1 g3 g4⟩

/-! ## The unit reads -/

/-- The tag byte of a node read at its handle (`cmpb $c, 0(%r15,%rdx,4)`): the low byte of unit `h`. -/
theorem tag8n {us : List (BitVec 32)} {h c : Nat} (ht : ConLecheX86.Prove.Store.fld (hdrAt us h) 0 8 = c) :
    BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 c := by
  apply BitVec.eq_of_toNat_eq
  have hc : c < 256 := by rw [← ht]; unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
  have := tag32u us h
  rw [ht] at this
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
  omega

/-- The 32-bit compare of a tag byte loaded by `movzbl 0(%r15,%rdx,4)`. -/
theorem tag32b_ne {us : List (BitVec 32)} {h : Nat} {v : NodeL}
    (ht : ConLecheX86.Prove.Store.fld (hdrAt us h) 0 8 = tagOf (.l v)) {c : Nat} (hc : c < 2 ^ 32)
    (hne : tagOf (.l v) ≠ c) : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) ≠ BitVec.ofNat 32 c := by
  rw [tag8n ht]; intro he
  have := congrArg BitVec.toNat he
  have h1 := tagOf_lt v
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

/-- The right child of a packed children word at unit `h + 2` is unit `h + 3`, read whole
(`movl 12(%r15,%rbx,4), %edx`; record `Zeroness.hi_half`). -/
theorem kid_hi {us : List (BitVec 32)} {h a b : Nat} (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : (BitVec.setWidth 64 (us.getD (h + 3) 0#32)).toNat = b :=
  unit_val (u64At_pack hf ha hb).2 hb

/-- The left child, unit `h + 2` (`movl 8(%r15,%rbx,4), %edi`; record `Zeroness.lo_half`). -/
theorem kid_lo {us : List (BitVec 32)} {h a b : Nat} (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : (BitVec.setWidth 64 (us.getD (h + 2) 0#32)).toNat = a :=
  unit_val (u64At_pack hf ha hb).1 ha

/-- A right child that no rule takes has a tag other than 18, 19, 20. -/
theorem untaken {σ : RState} {a b : Handle} (h : taken (rc σ (.imax a b)) = false) :
    ∀ vb, σ.store.viewL? b = some vb → tagOf (.l vb) ≠ 18 ∧ tagOf (.l vb) ≠ 19 ∧ tagOf (.l vb) ≠ 20 := by
  intro vb hvb
  simp only [rc, hvb] at h
  cases vb <;> simp_all [taken, tagOf]

/-- The reads of the dispatch on one `imax` side (`r` its handle) whose right child no rule takes. -/
theorem side_un {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {r : BitVec 64} {a b : Handle}
    (hv : st.viewL? r.toNat = some (.imax a b)) (hd : (st.decodeL r.toNat).isSome)
    (h1 : ∀ vb, st.viewL? b = some vb → tagOf (.l vb) ≠ 18 ∧ tagOf (.l vb) ≠ 19 ∧ tagOf (.l vb) ≠ 20) :
    r.toNat + 3 < img.us.length ∧ (BitVec.setWidth 64 (img.us.getD (r.toNat + 3) 0#32)).toNat < img.us.length ∧
    BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64 (img.us.getD (r.toNat + 3) 0#32)).toNat 0#32) ≠ 20#8 ∧
    BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64 (img.us.getD (r.toNat + 3) 0#32)).toNat 0#32)) ≠ 19#32 ∧
    BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64 (img.us.getD (r.toNat + 3) 0#32)).toNat 0#32)) ≠ 18#32 := by
  obtain ⟨hlen, -, hfo, h32⟩ := lnodeI hok hv
  replace hfo : u64At img.us (r.toNat + 2) = pack a b := hfo
  have hk := kids_imax hv hd
  have ha : @LT.lt Nat instLTNat a r.toNat := hk.1
  have hb : @LT.lt Nat instLTNat b r.toNat := hk.2.1
  obtain ⟨vb, hvb⟩ := view_of_isSome hk.2.2.2
  obtain ⟨hlenb, htagb, -, hb32⟩ := lnodeI hok hvb
  obtain ⟨n18, n19, n20⟩ := h1 vb hvb
  have hbn := kid_hi hfo (by omega) (by omega)
  rw [hbn]
  exact ⟨by omega, by omega, tag8_ne (tag8n htagb) (by decide) n20, tag32b_ne htagb (by decide) n19,
    tag32b_ne htagb (by decide) n18⟩

/-- A right child that is not a parameter has a tag other than 20. -/
theorem unparam {σ : RState} {a b : Handle} (h : isParam (rc σ (.imax a b)) = false) :
    ∀ vb, σ.store.viewL? b = some vb → tagOf (.l vb) ≠ 20 := by
  intro vb hvb
  simp only [rc, hvb] at h
  cases vb <;> simp_all [isParam, tagOf]

theorem side_np {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {r : BitVec 64} {a b : Handle}
    (hv : st.viewL? r.toNat = some (.imax a b)) (hd : (st.decodeL r.toNat).isSome)
    (h1 : ∀ vb, st.viewL? b = some vb → tagOf (.l vb) ≠ 20) :
    r.toNat + 3 < img.us.length ∧ (BitVec.setWidth 64 (img.us.getD (r.toNat + 3) 0#32)).toNat < img.us.length ∧
    BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64 (img.us.getD (r.toNat + 3) 0#32)).toNat 0#32) ≠ 20#8 := by
  obtain ⟨hlen, -, hfo, h32⟩ := lnodeI hok hv
  replace hfo : u64At img.us (r.toNat + 2) = pack a b := hfo
  have hk := kids_imax hv hd
  have ha : @LT.lt Nat instLTNat a r.toNat := hk.1
  have hb : @LT.lt Nat instLTNat b r.toNat := hk.2.1
  obtain ⟨vb, hvb⟩ := view_of_isSome hk.2.2.2
  obtain ⟨hlenb, htagb, -, hb32⟩ := lnodeI hok hvb
  have hbn := kid_hi hfo (by omega) (by omega)
  rw [hbn]
  exact ⟨by omega, by omega, tag8_ne (tag8n htagb) (by decide) (h1 vb hvb)⟩

end Imax1

open Imax1
open ConLecheX86.Prove.Lvl.Leq.Imax1 (kids_imax view_of_isSome tagOf_lt tag32_ne tag8_ne eax_tag tag19 i1stops i3stops i5stops split24)

variable [XHost]

theorem at_r2 {k : Nat} (hk : XInfixAt code k) : XInfixAt b_c_r2 (
    k + b_leq.length + b_core.length + b_c_miss.length + b_c_top.length + b_c_c2.length + b_c_rest.length
    + b_c_a2.length + b_c_a3.length + b_c_a4.length + b_c_a5.length + b_c_a6.length + b_c_a7.length
    + b_c_a9.length + b_c_r1.length) := by
  unfold code at hk
  iterate 12 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by simp only [List.length_append, Nat.add_assoc])

theorem at_r3 {k : Nat} (hk : XInfixAt code k) : XInfixAt b_c_r3 (
    k + b_leq.length + b_core.length + b_c_miss.length + b_c_top.length + b_c_c2.length + b_c_rest.length
    + b_c_a2.length + b_c_a3.length + b_c_a4.length + b_c_a5.length + b_c_a6.length + b_c_a7.length
    + b_c_a9.length + b_c_r1.length + b_c_r2.length) := by
  unfold code at hk
  iterate 11 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by simp only [List.length_append, Nat.add_assoc])

theorem at_r5 {k : Nat} (hk : XInfixAt code k) : XInfixAt b_c_r5 (
    k + b_leq.length + b_core.length + b_c_miss.length + b_c_top.length + b_c_c2.length + b_c_rest.length
    + b_c_a2.length + b_c_a3.length + b_c_a4.length + b_c_a5.length + b_c_a6.length + b_c_a7.length
    + b_c_a9.length + b_c_r1.length + b_c_r2.length + b_c_r3.length) := by
  unfold code at hk
  iterate 10 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by simp only [List.length_append, Nat.add_assoc])

theorem at_r3do {k : Nat} (hk : XInfixAt code k) : XInfixAt b_c_r3do (
    k + b_leq.length + b_core.length + b_c_miss.length + b_c_top.length + b_c_c2.length + b_c_rest.length
    + b_c_a2.length + b_c_a3.length + b_c_a4.length + b_c_a5.length + b_c_a6.length + b_c_a7.length
    + b_c_a9.length + b_c_r1.length + b_c_r2.length + b_c_r3.length + b_c_r5.length) := by
  unfold code at hk
  iterate 9 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by simp only [List.length_append, Nat.add_assoc])

theorem at_r5do {k : Nat} (hk : XInfixAt code k) : XInfixAt b_c_r5do (
    k + b_leq.length + b_core.length + b_c_miss.length + b_c_top.length + b_c_c2.length + b_c_rest.length
    + b_c_a2.length + b_c_a3.length + b_c_a4.length + b_c_a5.length + b_c_a6.length + b_c_a7.length
    + b_c_a9.length + b_c_r1.length + b_c_r2.length + b_c_r3.length + b_c_r5.length + b_c_r3do.length
    + b_c_r4do.length) := by
  unfold code at hk
  iterate 7 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by simp only [List.length_append, Nat.add_assoc])

/-! ## R1: a parameter under the left `imax` -/

set_option maxHeartbeats 4000000 in
theorem r_r1_c1 {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.r1 .c1 σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, vl, vr, hvl, hvr, hax, hcx, hic, hM⟩ := hpre
  obtain ⟨a, q, p, rfl, hq⟩ := icase_c1 hic
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ := id hfr
  have hok := hst.1.imgOK
  have hrB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hst.2.2.1
  obtain ⟨hlenl, htagl, hfol, hl32⟩ := lnodeI hok hvl
  replace hfol : u64At img.us (s.regs.rbx.toBitVec.toNat + 2) = pack a q := hfol
  obtain ⟨hlenq, htagq, -, hq32⟩ := lnodeI hok hq
  have hkid := kids_imax hvl hlp.2.2.1.2
  have ha : @LT.lt Nat instLTNat a s.regs.rbx.toBitVec.toNat := hkid.1
  have hqb : @LT.lt Nat instLTNat q s.regs.rbx.toBitVec.toNat := hkid.2.1
  have hea : BitVec.setWidth 32 s.regs.rax.toBitVec = 19#32 := by rw [eax_tag hax]; rfl
  have hqn := kid_hi hfol (by omega) (by omega)
  have hjl : s.regs.rbx.toBitVec.toNat + 3 < img.us.length := by omega
  have hjq : (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat < img.us.length := by
    rw [hqn]; omega
  have hXq : BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64
      (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat 0#32) = 20#8 := by
    rw [hqn]; exact tag8n htagq
  simp only [CM, LCells, StoreCells2]
  rw [← h14, ← h15]
  have hid := fun (_ : Unit) => (⟨hfr, hst, hlp, hq, hM, h14, h15, hq32, hkid, hqn⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _)
  clear cs hrec hmem hfr hst hlp hvr hcx hq hvl hax hic hM hsp hal h14 h15 hdf hkept hlo hlim hsa hke hok hlenl
    htagl hl32 hfol hlenq htagq hq32 hkid ha hqb hqn
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
  obtain ⟨rd3, ra3⟩ := hU.unit s.regs.rbx.toBitVec 12 3 rfl hjl
  obtain ⟨rd4, ra4⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)) hjq
  xrun hk
  all_goals (refine match hid () with
    | ⟨hfr, hst, hlp, hq, hM, h14, h15, hq32, hkid, hqn⟩ => ?_; clear hid)
  xcut (.byc σ img vi)
  · refine ⟨hfr, hst, hlp, p, ?_, ?_, ?_, ?_⟩
    · show (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat < 2 ^ 32
      rw [hqn]; exact hq32
    · show σ.store.viewL? (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = _
      rw [hqn]; exact hq
    · show (σ.store.decodeL (BitVec.setWidth 64
        (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat).isSome = true
      rw [hqn]; exact hkid.2.2.2
    · show M0 x t = byCasesLHF2 s.regs.r13.toBitVec.toNat (BitVec.setWidth 64
        (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat p s.regs.rbx.toBitVec.toNat
        s.regs.rbp.toBitVec.toNat s.regs.r12.toBitVec.toInt σ
      rw [hqn, hM, ir_r1 _ _ _ _ _ a q p vr hq]
  · simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
  · show 8 * s.regs.r13.toBitVec.toNat + 1 < 8 * s.regs.r13.toBitVec.toNat + 3
    omega

set_option maxHeartbeats 4000000 in
theorem r_r1_c2 {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.r1 .c2 σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, vl, vr, hvl, hvr, hax, hcx, hic, hM⟩ := hpre
  obtain ⟨h1, x', q, p, rfl, hq⟩ := icase_c2 hic
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ := id hfr
  have hok := hst.1.imgOK
  have hrB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hst.2.2.1
  obtain ⟨hlenr, htagr, hfor, hr32⟩ := lnodeI hok hvr
  replace hfor : u64At img.us (s.regs.rbp.toBitVec.toNat + 2) = pack x' q := hfor
  obtain ⟨hlenq, htagq, -, hq32⟩ := lnodeI hok hq
  have hkid := kids_imax hvr hlp.2.2.2.1.2
  have hx' : @LT.lt Nat instLTNat x' s.regs.rbp.toBitVec.toNat := hkid.1
  have hqb : @LT.lt Nat instLTNat q s.regs.rbp.toBitVec.toNat := hkid.2.1
  have hec : BitVec.setWidth 32 s.regs.rcx.toBitVec = 19#32 := by rw [eax_tag hcx]; rfl
  have hqn := kid_hi hfor (by omega) (by omega)
  have hjr : s.regs.rbp.toBitVec.toNat + 3 < img.us.length := by omega
  have hjq : (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat < img.us.length := by
    rw [hqn]; omega
  have hXq : BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64
      (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat 0#32) = 20#8 := by
    rw [hqn]; exact tag8n htagq
  have hM' : M0 x t = byCasesLHF2 s.regs.r13.toBitVec.toNat q p s.regs.rbx.toBitVec.toNat
      s.regs.rbp.toBitVec.toNat s.regs.r12.toBitVec.toInt σ := by
    rw [hM, ir_r2 _ _ _ _ _ vl x' q p h1 hq]
  simp only [CM, LCells, StoreCells2]
  rw [← h14, ← h15]
  by_cases hli : ∃ a b, vl = .imax a b
  · obtain ⟨a, b, rfl⟩ := hli
    obtain ⟨hjl, hjb, hXb⟩ := side_np hok hvl hlp.2.2.1.2 (unparam h1)
    have hea : BitVec.setWidth 32 s.regs.rax.toBitVec = 19#32 := by rw [eax_tag hax]; rfl
    have hid := fun (_ : Unit) => (⟨hfr, hst, hlp, hq, h14, h15, hq32, hkid, hqn, hM', hax⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear cs hrec hmem hfr hst hlp hq hvr hcx hsp hal h14 h15 hdf hkept hlo hlim hsa hke hok hlenr htagr hr32 hfor
      hlenq htagq hq32 hkid hx' hqb hqn hM' hvl hax h1 hic hM
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
    obtain ⟨rd3, ra3⟩ := hU.unit s.regs.rbx.toBitVec 12 3 rfl hjl
    obtain ⟨rd4, ra4⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)) hjb
    obtain ⟨rd5, ra5⟩ := hU.unit s.regs.rbp.toBitVec 12 3 rfl hjr
    obtain ⟨rd6, ra6⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)) hjq
    xrun hk
    all_goals (refine match hid () with
      | ⟨hfr, hst, hlp, hq, h14, h15, hq32, hkid, hqn, hM', hax⟩ => ?_; clear hid)
    xcut (.byc σ img vi)
    · refine ⟨hfr, hst, hlp, p, ?_, ?_, ?_, ?_⟩
      · show (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat < 2 ^ 32
        rw [hqn]; exact hq32
      · show σ.store.viewL? (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat = _
        rw [hqn]; exact hq
      · show (σ.store.decodeL (BitVec.setWidth 64
          (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat).isSome = true
        rw [hqn]; exact hkid.2.2.2
      · show M0 x t = byCasesLHF2 s.regs.r13.toBitVec.toNat (BitVec.setWidth 64
          (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat p s.regs.rbx.toBitVec.toNat
          s.regs.rbp.toBitVec.toNat s.regs.r12.toBitVec.toInt σ
        rw [hqn]; exact hM'
    · simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · show 8 * s.regs.r13.toBitVec.toNat + 1 < 8 * s.regs.r13.toBitVec.toNat + 3
      omega
  · have hne : BitVec.setWidth 32 s.regs.rax.toBitVec ≠ 19#32 :=
      tag32_ne (eax_tag hax) (by decide) (fun e => hli (tag19 e))
    have hid := fun (_ : Unit) => (⟨hfr, hst, hlp, hq, h14, h15, hq32, hkid, hqn, hM'⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _)
    clear cs hrec hmem hfr hst hlp hvl hax h1 hq hvr hcx hic hM hsp hal h14 h15 hdf hkept hlo hlim hsa hke hok hlenr
      htagr hr32 hfor hlenq htagq hq32 hkid hx' hqb hqn hM' hli
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
    obtain ⟨rd5, ra5⟩ := hU.unit s.regs.rbp.toBitVec 12 3 rfl hjr
    obtain ⟨rd6, ra6⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)) hjq
    xstep 3
    rotate_left 1
    · exact absurd (by assumption) hne
    refine X86WP.Loop.exit_goto_at (at_r2 hk) (X86WP.Loop.label_head (at_r2 hk) rfl) rfl ?_
    xrun hk
    all_goals (refine match hid () with
      | ⟨hfr, hst, hlp, hq, h14, h15, hq32, hkid, hqn, hM'⟩ => ?_; clear hid)
    xcut (.byc σ img vi)
    · refine ⟨hfr, hst, hlp, p, ?_, ?_, ?_, ?_⟩
      · show (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat < 2 ^ 32
        rw [hqn]; exact hq32
      · show σ.store.viewL? (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat = _
        rw [hqn]; exact hq
      · show (σ.store.decodeL (BitVec.setWidth 64
          (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat).isSome = true
        rw [hqn]; exact hkid.2.2.2
      · show M0 x t = byCasesLHF2 s.regs.r13.toBitVec.toNat (BitVec.setWidth 64
          (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat p s.regs.rbx.toBitVec.toNat
          s.regs.rbp.toBitVec.toNat s.regs.r12.toBitVec.toInt σ
        rw [hqn]; exact hM'
    · simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · show 8 * s.regs.r13.toBitVec.toNat + 1 < 8 * s.regs.r13.toBitVec.toNat + 3
      omega

set_option maxHeartbeats 4000000 in
theorem r_r1_cn {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.r1 .cn σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, vl, vr, hvl, hvr, hax, hcx, hic, hM⟩ := hpre
  obtain ⟨h1, h2⟩ := icase_cn hic
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ := id hfr
  have hok := hst.1.imgOK
  have hrB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hst.2.2.1
  have hM' : M0 x t = .ok (none, σ) := by rw [hM, ir_none _ _ _ _ _ vl vr h1 h2]
  simp only [CM, LCells, StoreCells2]
  rw [← h14, ← h15]
  by_cases hli : ∃ a b, vl = .imax a b
  · obtain ⟨a, b, rfl⟩ := hli
    have hea : BitVec.setWidth 32 s.regs.rax.toBitVec = 19#32 := by rw [eax_tag hax]; rfl
    obtain ⟨hjl, hjb, hXb, n19b, n18b⟩ := side_un hok hvl hlp.2.2.1.2 (untaken h1)
    by_cases hri : ∃ x' k', vr = .imax x' k'
    · obtain ⟨x', k', rfl⟩ := hri
      have hec : BitVec.setWidth 32 s.regs.rcx.toBitVec = 19#32 := by rw [eax_tag hcx]; rfl
      obtain ⟨hjr, hjk, hXk, n19k, n18k⟩ := side_un hok hvr hlp.2.2.2.1.2 (untaken h2)
      have hid := fun (_ : Unit) => (⟨hfr, hst, hlp, h14, h15, hok, hM', hax, hvr, hcx, h2⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear cs hrec hmem hfr hst hlp hsp hal h14 h15 hdf hkept hlo hlim hsa hke hok hM' hvl hax h1 hvr hcx h2 hic hM
      xnorm
      refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
      obtain ⟨rd3, ra3⟩ := hU.unit s.regs.rbx.toBitVec 12 3 rfl hjl
      obtain ⟨rd4, ra4⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)) hjb
      obtain ⟨rd5, ra5⟩ := hU.unit s.regs.rbp.toBitVec 12 3 rfl hjr
      obtain ⟨rd6, ra6⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)) hjk
      xrun hk stops i1stops
      all_goals (refine match hid () with
        | ⟨hfr, hst, hlp, h14, h15, hok, hM', hax, hvr, hcx, h2⟩ => ?_; clear hid)
      intro m' hm'
      exact none_runs hk _ hfr hst hM' (by simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm')
    · have hnc : BitVec.setWidth 32 s.regs.rcx.toBitVec ≠ 19#32 :=
        tag32_ne (eax_tag hcx) (by decide) (fun e => hri (tag19 e))
      have hid := fun (_ : Unit) => (⟨hfr, hst, hlp, hvr, hcx, h2, h14, h15, hok, hM', hax, hri⟩ : _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear cs hrec hmem hfr hst hlp hvr hcx h2 hsp hal h14 h15 hdf hkept hlo hlim hsa hke hok hM' hvl hax hic hM h1
        hri
      xnorm
      refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
      obtain ⟨rd3, ra3⟩ := hU.unit s.regs.rbx.toBitVec 12 3 rfl hjl
      obtain ⟨rd4, ra4⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)) hjb
      xrun hk stops ["lvl_leq_core__r2"]
      refine X86WP.Loop.exit_goto_at (at_r2 hk) (X86WP.Loop.label_head (at_r2 hk) rfl) rfl ?_
      xstep 3
      rotate_left 1
      · exact absurd (by assumption) hnc
      xrun hk stops ["lvl_leq_core__r5"]
      refine X86WP.Loop.exit_goto_at (at_r5 hk) (X86WP.Loop.label_head (at_r5 hk) rfl) rfl ?_
      xrun hk stops i1stops
      all_goals (refine match hid () with
        | ⟨hfr, hst, hlp, hvr, hcx, h2, h14, h15, hok, hM', hax, hri⟩ => ?_; clear hid)
      intro m' hm'
      exact none_runs hk _ hfr hst hM' (by simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm')
  · have hne : BitVec.setWidth 32 s.regs.rax.toBitVec ≠ 19#32 :=
      tag32_ne (eax_tag hax) (by decide) (fun e => hli (tag19 e))
    by_cases hri : ∃ x' k', vr = .imax x' k'
    · obtain ⟨x', k', rfl⟩ := hri
      have hec : BitVec.setWidth 32 s.regs.rcx.toBitVec = 19#32 := by rw [eax_tag hcx]; rfl
      obtain ⟨hjr, hjk, hXk, n19k, n18k⟩ := side_un hok hvr hlp.2.2.2.1.2 (untaken h2)
      have hid := fun (_ : Unit) => (⟨hfr, hst, h14, h15, hM', hcx⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear cs hrec hmem hfr hst hlp hvl hax h1 hsp hal h14 h15 hdf hkept hlo hlim hsa hke hok hM' hli hvr hcx hic
        hM h2
      xnorm
      refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
      obtain ⟨rd5, ra5⟩ := hU.unit s.regs.rbp.toBitVec 12 3 rfl hjr
      obtain ⟨rd6, ra6⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)) hjk
      xstep 3
      rotate_left 1
      · exact absurd (by assumption) hne
      refine X86WP.Loop.exit_goto_at (at_r2 hk) (X86WP.Loop.label_head (at_r2 hk) rfl) rfl ?_
      xrun hk stops ["lvl_leq_core__r3"]
      refine X86WP.Loop.exit_goto_at (at_r3 hk) (X86WP.Loop.label_head (at_r3 hk) rfl) rfl ?_
      xstep 3
      rotate_left 1
      · exact absurd (by assumption) hne
      xrun hk stops i1stops
      all_goals (refine match hid () with
        | ⟨hfr, hst, h14, h15, hM', hcx⟩ => ?_; clear hid)
      intro m' hm'
      exact none_runs hk _ hfr hst hM' (by simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm')
    · have hnc : BitVec.setWidth 32 s.regs.rcx.toBitVec ≠ 19#32 :=
        tag32_ne (eax_tag hcx) (by decide) (fun e => hri (tag19 e))
      have hid := fun (_ : Unit) => (⟨hfr, hst, h14, h15, hM'⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear cs hrec hmem hfr hst hlp hvl hvr hax hcx hic hM h1 h2 hsp hal h14 h15 hdf hkept hlo hlim hsa hke hok hM'
        hli hri
      xstep 3
      rotate_left 1
      · exact absurd (by assumption) hne
      refine X86WP.Loop.exit_goto_at (at_r2 hk) (X86WP.Loop.label_head (at_r2 hk) rfl) rfl ?_
      xstep 3
      rotate_left 1
      · exact absurd (by assumption) hnc
      refine X86WP.Loop.exit_goto_at (at_r3 hk) (X86WP.Loop.label_head (at_r3 hk) rfl) rfl ?_
      xstep 3
      rotate_left 1
      · exact absurd (by assumption) hne
      refine X86WP.Loop.exit_goto_at (at_r5 hk) (X86WP.Loop.label_head (at_r5 hk) rfl) rfl ?_
      xrun hk stops i1stops
      all_goals (refine match hid () with
        | ⟨hfr, hst, h14, h15, hM'⟩ => ?_; clear hid)
      intro m' hm'
      exact none_runs hk _ hfr hst hM' (by simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm')

/-! ## R3 and R5: an `imax` under an `imax`, two maker calls -/

set_option maxHeartbeats 4000000 in
theorem r3do_runs {k : Nat} {V : Tables2} (hk : XInfixAt code k) (cs : Callees V) {N : Nat} {x : LArgs V}
    {R : SepProp} {ra : Int64} {t : MachineData} {σ : RState} {img : StoreImg2} {vi : V.Img} {s : MachineData}
    {mu : Nat} {a b x' y : Handle} {vr : NodeL}
    (hfr : Fr x t s) (hst : St x t σ img vi) (hlp : Lp N t s σ 1)
    (hvl : σ.store.viewL? s.regs.rbx.toBitVec.toNat = some (.imax a b))
    (hb : σ.store.viewL? b = some (.imax x' y)) (h2 : isParam (rc σ vr) = false)
    (hdx : s.regs.rdx.toBitVec.toNat = b)
    (hM : M0 x t = imaxRulesLHF2 s.regs.r13.toBitVec.toNat s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat
      (.imax a b) vr s.regs.r12.toBitVec.toInt σ)
    (hmeas : 8 * s.regs.r13.toBitVec.toNat < mu)
    (hm0 : s.dmem ⊨ CM x t R ra img vi s.regs.rsp.toBitVec) :
    Runs (Kraken.Labels.label! "lvl_leq_core__r3do") s (Tg V N x R ra t mu) := by
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ := id hfr
  obtain ⟨hP, hacc⟩ := id hst
  have hok := hP.imgOK
  have hvok := hP.tabs
  have hva := hP.tacc
  have hls := hP.ls
  rw [← h14, ← h15] at hacc
  rw [← h14] at hva
  have hrB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := hacc.2.1
  obtain ⟨hlenl, -, hfol, hl32⟩ := lnodeI hok hvl
  replace hfol : u64At img.us (s.regs.rbx.toBitVec.toNat + 2) = pack a b := hfol
  have hkl := kids_imax hvl hlp.2.2.1.2
  have ha : @LT.lt Nat instLTNat a s.regs.rbx.toBitVec.toNat := hkl.1
  have hbb : @LT.lt Nat instLTNat b s.regs.rbx.toBitVec.toNat := hkl.2.1
  obtain ⟨hlenb, -, hfob, hb32⟩ := lnodeI hok hb
  replace hfob : u64At img.us (s.regs.rdx.toBitVec.toNat + 2) = pack x' y := by rw [hdx]; exact hfob
  have hkb := kids_imax hb hkl.2.2.2
  have hx' : @LT.lt Nat instLTNat x' b := hkb.1
  have hy : @LT.lt Nat instLTNat y b := hkb.2.1
  have hjl : s.regs.rbx.toBitVec.toNat + 3 < img.us.length := by omega
  have hjb1 : s.regs.rdx.toBitVec.toNat + 3 < img.us.length := by omega
  have hcs : cSlack = 331776 := rfl
  have hsN : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have e1 := hsa.2.1
    have e2 := hlim
    rw [hsp] at e1 e2 ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e1 e2 ⊢
    omega
  have h64 := StackArea.below (n := 96) hsa (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at h64
  suffices h : ExitS (fun a s' => Runs a s' (Tg V N x R ra t mu)) (Kraken.Labels.label! "lvl_leq_core__r3do") s
      (SepProp.Satisfies (CM x t R ra img vi s.regs.rsp.toBitVec)) from h s.dmem hm0
  simp only [Tg, CM, LCells, StoreCells2]
  rw [← h14, ← h15, split24 (by omega)]
  refine X86WP.Loop.exit_goto_at (at_r3do hk) (X86WP.Loop.label_head (at_r3do hk) rfl) rfl ?_
  xstep 2
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
  obtain ⟨rd2, ra2⟩ := hU.unit s.regs.rbx.toBitVec 8 2 rfl (by omega)
  obtain ⟨rd3, ra3⟩ := hU.unit s.regs.rdx.toBitVec 12 3 rfl hjb1
  xrun hk
  have hlo8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have ea : (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = a :=
    kid_lo hfol (by omega) (by omega)
  have ey : (BitVec.setWidth 64 (img.us.getD (s.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat = y :=
    kid_hi hfob (by omega) (by omega)
  obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp hkl.2.2.1
  obtain ⟨lb, hlb⟩ := Option.isSome_iff_exists.mp hkl.2.2.2
  obtain ⟨ly, hly⟩ := Option.isSome_iff_exists.mp hkb.2.2.2
  refine wpS_callMk (F := ?F1) X86WP.tgt_label cs.mkIMax ⟨σ.store, img, vi⟩ x.lim x.lo ?hmem hok hvok ?hneed
    hlo8 hacc hva h64 hal hdf ?hret ?hend
  case hmem => simp only [LAt, LCells, StoreCells2]; xent
  case hneed =>
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [ea, ey, hla, hly]; exact ⟨rfl, rfl⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
  case hret =>
    intro s1 st1 img1 vi1 hz1 hok1 hvok1 hva1 hg1 hfz1
    simp only [afterCall] at hz1 hfz1
    dsimp only at hva1 hg1
    simp only [callEntry, Reg64s.get64, Reg64s.set64] at hz1
    rw [ea, ey] at hz1
    obtain ⟨-, hX1, hd1⟩ := ConLecheX86.Link.mkLIMax2_spec_WF2 hok.wf2 hla hly hz1
    have hi1 : σ.store.intern2 (.l (.imax a y)) = some (s1.regs.rax.toBitVec.toNat, st1) := hz1
    have hP1 : LPost V s.regs.r14.toBitVec σ { σ with store := st1 } img img1 vi1 :=
      LPost.intern hls hok (by simp only [Store.KidsOK, hla, hly, Option.isSome_some, and_self]) hi1 hok1 hvok1 hva1
        hg1 hfz1
    have ht32 := decodeL_lt32 hok1 hd1
    simp only [LAt, LCells, StoreCells2, sepConj_assoc]
    xrun hk
    have hlb1 := decodeL_ext hX1 hlb
    have e1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = s1.regs.rax.toBitVec.toNat := by
      simp only [BitVec.toNat_setWidth]; omega
    have eb : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = b := by
      simp only [BitVec.toNat_setWidth]; omega
    have hacc1 := LPost.acc hP1 hacc
    refine wpS_callMk (F := ?F2) X86WP.tgt_label cs.mkMax ⟨st1, img1, vi1⟩ x.lim x.lo ?hmem hok1 hvok1 ?hneed
      hlo8 hacc1 hva1 h64 hal rfl ?hret ?hend
    case hmem => simp only [LAt, LCells, StoreCells2]; xent
    case hneed =>
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [e1, eb, hd1, hlb1]; exact ⟨rfl, rfl⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
    case hret =>
      intro s2 st2 img2 vi2 hz2 hok2 hvok2 hva2 hg2 hfz2
      simp only [afterCall] at hz2 hfz2
      dsimp only at hva2 hg2
      simp only [callEntry, Reg64s.get64, Reg64s.set64] at hz2
      rw [e1, eb] at hz2
      obtain ⟨-, hX2, hd2⟩ := ConLecheX86.Link.mkLMax2_spec_WF2 hok1.wf2 hd1 hlb1 hz2
      have hi2 : st1.intern2 (.l (.max s1.regs.rax.toBitVec.toNat b)) = some (s2.regs.rax.toBitVec.toNat, st2) := hz2
      have hP2 : LPost V s.regs.r14.toBitVec { σ with store := st1 } { σ with store := st2 } img1 img2 vi2 :=
        LPost.intern hP1.ls hok1 (by simp only [Store.KidsOK, hd1, hlb1, Option.isSome_some, and_self]) hi2 hok2
          hvok2 hva2 hg2 hfz2
      have hm32 := decodeL_lt32 hok2 hd2
      simp only [LAt, LCells, StoreCells2, sepConj_assoc]
      xrun hk
      have e2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = s2.regs.rax.toBitVec.toNat := by
        simp only [BitVec.toNat_setWidth]; omega
      have hP12 : LPost V t.regs.r14.toBitVec σ { σ with store := st2 } img img2 vi2 := by
        rw [← h14]; exact hP1.trans hP2
      xcut (.top { σ with store := st2 } img2 vi2)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩, ⟨hP.trans hP12, LPost.acc hP12 hst.2⟩,
          ⟨?_, hlp.2.1, ⟨?_, ?_⟩, ConLecheX86.F2.Prove.Lvl.LeqR1.LArg.post hP2
            (ConLecheX86.F2.Prove.Lvl.LeqR1.LArg.post hP1 hlp.2.2.2.1), ?_⟩, ?_⟩
        · show s.regs.r13.toBitVec.toNat + 0 ≤ fuel0 t
          have := hlp.1; omega
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat < 2 ^ 32
          rw [e2]; exact hm32
        · show (st2.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat).isSome = true
          rw [e2, hd2]; rfl
        · show s.regs.r12.toBitVec.toInt.natAbs + s.regs.r13.toBitVec.toNat + 0 < 2 ^ 63
          have := hlp.2.2.2.2; omega
        · show M0 x t = leqCoreLHF2 s.regs.r13.toBitVec.toNat
            (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat s.regs.rbp.toBitVec.toNat
            s.regs.r12.toBitVec.toInt { σ with store := st2 }
          rw [e2, hM, ConLecheX86.F2.Prove.Lvl.LeqR1.step_r3do _ _ _ _ h2 hb (internLH_ok hi1) (internLH_ok hi2)]
      · simp only [CM, LCells, StoreCells2]
        rw [← h14, ← h15, split24 (by omega)]
        xsep hm
      · show 8 * s.regs.r13.toBitVec.toNat < mu
        exact hmeas

set_option maxHeartbeats 4000000 in
theorem r5do_runs {k : Nat} {V : Tables2} (hk : XInfixAt code k) (cs : Callees V) {N : Nat} {x : LArgs V}
    {R : SepProp} {ra : Int64} {t : MachineData} {σ : RState} {img : StoreImg2} {vi : V.Img} {s : MachineData}
    {mu : Nat} {u kc j kk : Handle} {vl : NodeL}
    (hfr : Fr x t s) (hst : St x t σ img vi) (hlp : Lp N t s σ 1)
    (hvr : σ.store.viewL? s.regs.rbp.toBitVec.toNat = some (.imax u kc))
    (hkc : σ.store.viewL? kc = some (.imax j kk)) (h1 : taken (rc σ vl) = false)
    (hdx : s.regs.rdx.toBitVec.toNat = kc)
    (hM : M0 x t = imaxRulesLHF2 s.regs.r13.toBitVec.toNat s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat
      vl (.imax u kc) s.regs.r12.toBitVec.toInt σ)
    (hmeas : 8 * s.regs.r13.toBitVec.toNat < mu)
    (hm0 : s.dmem ⊨ CM x t R ra img vi s.regs.rsp.toBitVec) :
    Runs (Kraken.Labels.label! "lvl_leq_core__r5do") s (Tg V N x R ra t mu) := by
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ := id hfr
  obtain ⟨hP, hacc⟩ := id hst
  have hok := hP.imgOK
  have hvok := hP.tabs
  have hva := hP.tacc
  have hls := hP.ls
  rw [← h14, ← h15] at hacc
  rw [← h14] at hva
  have hrB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := hacc.2.1
  obtain ⟨hlenr, -, hfor, hr32⟩ := lnodeI hok hvr
  replace hfor : u64At img.us (s.regs.rbp.toBitVec.toNat + 2) = pack u kc := hfor
  have hkr := kids_imax hvr hlp.2.2.2.1.2
  have hu : @LT.lt Nat instLTNat u s.regs.rbp.toBitVec.toNat := hkr.1
  have hkb : @LT.lt Nat instLTNat kc s.regs.rbp.toBitVec.toNat := hkr.2.1
  obtain ⟨hlenk, -, hfok, hk32⟩ := lnodeI hok hkc
  replace hfok : u64At img.us (s.regs.rdx.toBitVec.toNat + 2) = pack j kk := by rw [hdx]; exact hfok
  have hkk := kids_imax hkc hkr.2.2.2
  have hj : @LT.lt Nat instLTNat j kc := hkk.1
  have hkk' : @LT.lt Nat instLTNat kk kc := hkk.2.1
  have hjr : s.regs.rbp.toBitVec.toNat + 3 < img.us.length := by omega
  have hjb1 : s.regs.rdx.toBitVec.toNat + 3 < img.us.length := by omega
  have hcs : cSlack = 331776 := rfl
  have hsN : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have e1 := hsa.2.1
    have e2 := hlim
    rw [hsp] at e1 e2 ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e1 e2 ⊢
    omega
  have h64 := StackArea.below (n := 96) hsa (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at h64
  suffices h : ExitS (fun a s' => Runs a s' (Tg V N x R ra t mu)) (Kraken.Labels.label! "lvl_leq_core__r5do") s
      (SepProp.Satisfies (CM x t R ra img vi s.regs.rsp.toBitVec)) from h s.dmem hm0
  simp only [Tg, CM, LCells, StoreCells2]
  rw [← h14, ← h15, split24 (by omega)]
  refine X86WP.Loop.exit_goto_at (at_r5do hk) (X86WP.Loop.label_head (at_r5do hk) rfl) rfl ?_
  xstep 2
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
  obtain ⟨rd2, ra2⟩ := hU.unit s.regs.rbp.toBitVec 8 2 rfl (by omega)
  obtain ⟨rd3, ra3⟩ := hU.unit s.regs.rdx.toBitVec 12 3 rfl hjb1
  xrun hk
  have hlo8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have ea : (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = u :=
    kid_lo hfor (by omega) (by omega)
  have ey : (BitVec.setWidth 64 (img.us.getD (s.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat = kk :=
    kid_hi hfok (by omega) (by omega)
  obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp hkr.2.2.1
  obtain ⟨lb, hlb⟩ := Option.isSome_iff_exists.mp hkr.2.2.2
  obtain ⟨ly, hly⟩ := Option.isSome_iff_exists.mp hkk.2.2.2
  refine wpS_callMk (F := ?F1) X86WP.tgt_label cs.mkIMax ⟨σ.store, img, vi⟩ x.lim x.lo ?hmem hok hvok ?hneed
    hlo8 hacc hva h64 hal hdf ?hret ?hend
  case hmem => simp only [LAt, LCells, StoreCells2]; xent
  case hneed =>
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [ea, ey, hla, hly]; exact ⟨rfl, rfl⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
  case hret =>
    intro s1 st1 img1 vi1 hz1 hok1 hvok1 hva1 hg1 hfz1
    simp only [afterCall] at hz1 hfz1
    dsimp only at hva1 hg1
    simp only [callEntry, Reg64s.get64, Reg64s.set64] at hz1
    rw [ea, ey] at hz1
    obtain ⟨-, hX1, hd1⟩ := ConLecheX86.Link.mkLIMax2_spec_WF2 hok.wf2 hla hly hz1
    have hi1 : σ.store.intern2 (.l (.imax u kk)) = some (s1.regs.rax.toBitVec.toNat, st1) := hz1
    have hP1 : LPost V s.regs.r14.toBitVec σ { σ with store := st1 } img img1 vi1 :=
      LPost.intern hls hok (by simp only [Store.KidsOK, hla, hly, Option.isSome_some, and_self]) hi1 hok1 hvok1 hva1
        hg1 hfz1
    have ht32 := decodeL_lt32 hok1 hd1
    simp only [LAt, LCells, StoreCells2, sepConj_assoc]
    xrun hk
    have hlb1 := decodeL_ext hX1 hlb
    have e1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = s1.regs.rax.toBitVec.toNat := by
      simp only [BitVec.toNat_setWidth]; omega
    have eb : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = kc := by
      simp only [BitVec.toNat_setWidth]; omega
    have hacc1 := LPost.acc hP1 hacc
    refine wpS_callMk (F := ?F2) X86WP.tgt_label cs.mkMax ⟨st1, img1, vi1⟩ x.lim x.lo ?hmem hok1 hvok1 ?hneed
      hlo8 hacc1 hva1 h64 hal rfl ?hret ?hend
    case hmem => simp only [LAt, LCells, StoreCells2]; xent
    case hneed =>
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [e1, eb, hd1, hlb1]; exact ⟨rfl, rfl⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
    case hret =>
      intro s2 st2 img2 vi2 hz2 hok2 hvok2 hva2 hg2 hfz2
      simp only [afterCall] at hz2 hfz2
      dsimp only at hva2 hg2
      simp only [callEntry, Reg64s.get64, Reg64s.set64] at hz2
      rw [e1, eb] at hz2
      obtain ⟨-, hX2, hd2⟩ := ConLecheX86.Link.mkLMax2_spec_WF2 hok1.wf2 hd1 hlb1 hz2
      have hi2 : st1.intern2 (.l (.max s1.regs.rax.toBitVec.toNat kc)) = some (s2.regs.rax.toBitVec.toNat, st2) := hz2
      have hP2 : LPost V s.regs.r14.toBitVec { σ with store := st1 } { σ with store := st2 } img1 img2 vi2 :=
        LPost.intern hP1.ls hok1 (by simp only [Store.KidsOK, hd1, hlb1, Option.isSome_some, and_self]) hi2 hok2
          hvok2 hva2 hg2 hfz2
      have hm32 := decodeL_lt32 hok2 hd2
      simp only [LAt, LCells, StoreCells2, sepConj_assoc]
      xrun hk
      have e2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = s2.regs.rax.toBitVec.toNat := by
        simp only [BitVec.toNat_setWidth]; omega
      have hP12 : LPost V t.regs.r14.toBitVec σ { σ with store := st2 } img img2 vi2 := by
        rw [← h14]; exact hP1.trans hP2
      xcut (.top { σ with store := st2 } img2 vi2)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩, ⟨hP.trans hP12, LPost.acc hP12 hst.2⟩,
          ⟨?_, hlp.2.1, ConLecheX86.F2.Prove.Lvl.LeqR1.LArg.post hP2
            (ConLecheX86.F2.Prove.Lvl.LeqR1.LArg.post hP1 hlp.2.2.1), ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · show s.regs.r13.toBitVec.toNat + 0 ≤ fuel0 t
          have := hlp.1; omega
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat < 2 ^ 32
          rw [e2]; exact hm32
        · show (st2.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat).isSome = true
          rw [e2, hd2]; rfl
        · show s.regs.r12.toBitVec.toInt.natAbs + s.regs.r13.toBitVec.toNat + 0 < 2 ^ 63
          have := hlp.2.2.2.2; omega
        · show M0 x t = leqCoreLHF2 s.regs.r13.toBitVec.toNat s.regs.rbx.toBitVec.toNat
            (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat
            s.regs.r12.toBitVec.toInt { σ with store := st2 }
          rw [e2, hM, ConLecheX86.F2.Prove.Lvl.LeqR1.step_r5do _ _ _ _ h1 hkc (internLH_ok hi1) (internLH_ok hi2)]
      · simp only [CM, LCells, StoreCells2]
        rw [← h14, ← h15, split24 (by omega)]
        xsep hm
      · show 8 * s.regs.r13.toBitVec.toNat < mu
        exact hmeas

set_option maxHeartbeats 4000000 in
theorem r_r1_c3 {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.r1 .c3 σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, vl, vr, hvl, hvr, hax, hcx, hic, hM⟩ := hpre
  obtain ⟨h2, a, b, x', y, rfl, hb⟩ := icase_c3 hic
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ := id hfr
  have hok := hst.1.imgOK
  have hrB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hst.2.2.1
  obtain ⟨hlenl, htagl, hfol, hl32⟩ := lnodeI hok hvl
  replace hfol : u64At img.us (s.regs.rbx.toBitVec.toNat + 2) = pack a b := hfol
  have hkl := kids_imax hvl hlp.2.2.1.2
  have ha : @LT.lt Nat instLTNat a s.regs.rbx.toBitVec.toNat := hkl.1
  have hbb : @LT.lt Nat instLTNat b s.regs.rbx.toBitVec.toNat := hkl.2.1
  obtain ⟨hlenb, htagb, -, hb32⟩ := lnodeI hok hb
  have hea : BitVec.setWidth 32 s.regs.rax.toBitVec = 19#32 := by rw [eax_tag hax]; rfl
  have hbn := kid_hi hfol (by omega) (by omega)
  have hjl : s.regs.rbx.toBitVec.toNat + 3 < img.us.length := by omega
  have hjb : (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat < img.us.length := by
    rw [hbn]; omega
  have hXb : BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64
      (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat 0#32) ≠ 20#8 := by
    rw [hbn]; exact tag8_ne (tag8n htagb) (by decide) (by simp [tagOf])
  have hX32 : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64
      (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat 0#32)) = 19#32 := by
    rw [hbn, tag8n htagb]; rfl
  simp only [CM, LCells, StoreCells2]
  rw [← h14, ← h15]
  by_cases hri : ∃ x'' k', vr = .imax x'' k'
  · obtain ⟨x'', k', rfl⟩ := hri
    have hec : BitVec.setWidth 32 s.regs.rcx.toBitVec = 19#32 := by rw [eax_tag hcx]; rfl
    obtain ⟨hjr, hjk, hXk⟩ := side_np hok hvr hlp.2.2.2.1.2 (unparam h2)
    have hid := fun (_ : Unit) => (⟨cs, hfr, hst, hlp, hb, hvl, h14, h15, hbn, hcx, h2, hM⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear cs hrec hmem hfr hst hlp hb hvl hax hsp hal h14 h15 hdf hkept hlo hlim hsa hke hok hlenl htagl hl32 hfol
      hkl ha hbb hlenb htagb hb32 hbn hvr hcx h2 hic hM
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
    obtain ⟨rd3, ra3⟩ := hU.unit s.regs.rbx.toBitVec 12 3 rfl hjl
    obtain ⟨rd4, ra4⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)) hjb
    obtain ⟨rd5, ra5⟩ := hU.unit s.regs.rbp.toBitVec 12 3 rfl hjr
    obtain ⟨rd6, ra6⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)) hjk
    xrun hk stops i3stops
    all_goals (refine match hid () with
      | ⟨cs, hfr, hst, hlp, hb, hvl, h14, h15, hbn, hcx, h2, hM⟩ => ?_; clear hid)
    intro m' hm'
    exact r3do_runs hk cs hfr hst hlp hvl hb h2 hbn hM (Nat.lt_add_of_pos_right (by decide))
      (by simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm')
  · have hnc : BitVec.setWidth 32 s.regs.rcx.toBitVec ≠ 19#32 :=
      tag32_ne (eax_tag hcx) (by decide) (fun e => hri (tag19 e))
    have hid := fun (_ : Unit) => (⟨cs, hfr, hst, hlp, h2, hb, hvl, hM, h14, h15, hbn⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _)
    clear cs hrec hmem hfr hst hlp hvr hcx h2 hb hvl hax hic hM hsp hal h14 h15 hdf hkept hlo hlim hsa hke hok hlenl
      htagl hl32 hfol hkl ha hbb hlenb htagb hb32 hbn hri
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
    obtain ⟨rd3, ra3⟩ := hU.unit s.regs.rbx.toBitVec 12 3 rfl hjl
    obtain ⟨rd4, ra4⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)) hjb
    xrun hk stops ["lvl_leq_core__r2"]
    refine X86WP.Loop.exit_goto_at (at_r2 hk) (X86WP.Loop.label_head (at_r2 hk) rfl) rfl ?_
    xstep 3
    rotate_left 1
    · exact absurd (by assumption) hnc
    xrun hk stops i3stops
    all_goals (refine match hid () with
      | ⟨cs, hfr, hst, hlp, h2, hb, hvl, hM, h14, h15, hbn⟩ => ?_; clear hid)
    intro m' hm'
    exact r3do_runs hk cs hfr hst hlp hvl hb h2 hbn hM (Nat.lt_add_of_pos_right (by decide))
      (by simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm')

set_option maxHeartbeats 4000000 in
theorem r_r1_c5 {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.r1 .c5 σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, vl, vr, hvl, hvr, hax, hcx, hic, hM⟩ := hpre
  obtain ⟨h1, u, kc, j, kk, rfl, hkc⟩ := icase_c5 hic
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ := id hfr
  have hok := hst.1.imgOK
  have hrB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [h15]; exact hst.2.2.1
  obtain ⟨hlenr, htagr, hfor, hr32⟩ := lnodeI hok hvr
  replace hfor : u64At img.us (s.regs.rbp.toBitVec.toNat + 2) = pack u kc := hfor
  have hkr := kids_imax hvr hlp.2.2.2.1.2
  have hu : @LT.lt Nat instLTNat u s.regs.rbp.toBitVec.toNat := hkr.1
  have hkb : @LT.lt Nat instLTNat kc s.regs.rbp.toBitVec.toNat := hkr.2.1
  obtain ⟨hlenk, htagk, -, hk32⟩ := lnodeI hok hkc
  have hec : BitVec.setWidth 32 s.regs.rcx.toBitVec = 19#32 := by rw [eax_tag hcx]; rfl
  have hkn := kid_hi hfor (by omega) (by omega)
  have hjr : s.regs.rbp.toBitVec.toNat + 3 < img.us.length := by omega
  have hjk : (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat < img.us.length := by
    rw [hkn]; omega
  have hXk : BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64
      (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat 0#32) ≠ 20#8 := by
    rw [hkn]; exact tag8_ne (tag8n htagk) (by decide) (by simp [tagOf])
  have hX32 : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64
      (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat 0#32)) = 19#32 := by
    rw [hkn, tag8n htagk]; rfl
  simp only [CM, LCells, StoreCells2]
  rw [← h14, ← h15]
  by_cases hli : ∃ a b, vl = .imax a b
  · obtain ⟨a, b, rfl⟩ := hli
    have hea : BitVec.setWidth 32 s.regs.rax.toBitVec = 19#32 := by rw [eax_tag hax]; rfl
    obtain ⟨hjl, hjb, hXb, n19b, n18b⟩ := side_un hok hvl hlp.2.2.1.2 (untaken h1)
    have hid := fun (_ : Unit) => (⟨cs, hfr, hst, hlp, hkc, hvr, h14, h15, hkn, hax, h1, hM⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear cs hrec hmem hfr hst hlp hkc hvr hcx hsp hal h14 h15 hdf hkept hlo hlim hsa hke hok hlenr htagr hr32 hfor
      hkr hu hkb hlenk htagk hk32 hkn hvl hax h1 hic hM
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
    obtain ⟨rd3, ra3⟩ := hU.unit s.regs.rbx.toBitVec 12 3 rfl hjl
    obtain ⟨rd4, ra4⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)) hjb
    obtain ⟨rd5, ra5⟩ := hU.unit s.regs.rbp.toBitVec 12 3 rfl hjr
    obtain ⟨rd6, ra6⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)) hjk
    xrun hk stops i5stops
    all_goals (refine match hid () with
      | ⟨cs, hfr, hst, hlp, hkc, hvr, h14, h15, hkn, hax, h1, hM⟩ => ?_; clear hid)
    intro m' hm'
    exact r5do_runs hk cs hfr hst hlp hvr hkc h1 hkn hM (Nat.lt_add_of_pos_right (by decide))
      (by simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm')
  · have hne : BitVec.setWidth 32 s.regs.rax.toBitVec ≠ 19#32 :=
      tag32_ne (eax_tag hax) (by decide) (fun e => hli (tag19 e))
    have hid := fun (_ : Unit) => (⟨cs, hfr, hst, hlp, h1, hkc, hvr, hM, h14, h15, hkn⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear cs hrec hmem hfr hst hlp hvl hax h1 hkc hvr hcx hic hM hsp hal h14 h15 hdf hkept hlo hlim hsa hke hok
      hlenr htagr hr32 hfor hkr hu hkb hlenk htagk hk32 hkn hli
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img.us) (by xent) hrB (fun hU => ?_)
    obtain ⟨rd5, ra5⟩ := hU.unit s.regs.rbp.toBitVec 12 3 rfl hjr
    obtain ⟨rd6, ra6⟩ := hU.tag (BitVec.setWidth 64 (img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)) hjk
    xstep 3
    rotate_left 1
    · exact absurd (by assumption) hne
    refine X86WP.Loop.exit_goto_at (at_r2 hk) (X86WP.Loop.label_head (at_r2 hk) rfl) rfl ?_
    xrun hk stops ["lvl_leq_core__r3"]
    refine X86WP.Loop.exit_goto_at (at_r3 hk) (X86WP.Loop.label_head (at_r3 hk) rfl) rfl ?_
    xstep 3
    rotate_left 1
    · exact absurd (by assumption) hne
    xrun hk stops i5stops
    all_goals (refine match hid () with
      | ⟨cs, hfr, hst, hlp, h1, hkc, hvr, hM, h14, h15, hkn⟩ => ?_; clear hid)
    intro m' hm'
    exact r5do_runs hk cs hfr hst hlp hvr hkc h1 hkn hM (Nat.lt_add_of_pos_right (by decide))
      (by simp only [CM, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm')

end ConLecheX86.F2.Prove.Lvl.Leq
