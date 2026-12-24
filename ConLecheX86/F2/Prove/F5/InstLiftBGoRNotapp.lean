import ConLecheX86.Prove.F5.InstLiftGoRNotapp
import ConLecheX86.F2.Prove.F5.InstLiftBGoROut

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLiftB.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

/-- The low byte of the header word `hdrAt` (the cuts' form) is the header unit's low byte (the text's `al`). -/
theorem il_tag_hdr (us : List (BitVec 32)) (j : Nat) :
    BitVec.setWidth 8 (hdrAt us j) = BitVec.setWidth 8 (us.getD j 0#32) := by
  apply BitVec.eq_of_toNat_eq
  rw [show (0#32 : BitVec 32) = 0 from rfl]
  simp only [hdrAt, BitVec.toNat_setWidth]
  lia

/-- A tag byte `n` of a viewed node is its tag. -/
theorem il_tag_is {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) {n : Nat} (hn : n < 256)
    (ht : BitVec.setWidth 8 (img.us.getD h 0#32) = BitVec.ofNat 8 n) : tagOf (.e v) = n := by
  obtain ⟨⟨res, hh⟩, -⟩ := Walk.LiftGo.node_words hok hv
  have h1 : (BitVec.setWidth 8 (img.us.getD h 0#32)).toNat = tagOf (.e v) :=
    (il_tag8u img.us h).trans hh.tag
  rw [ht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h1
  exact h1.symm

/-- A tag byte other than `n` of a viewed node: the tag is not `n`. -/
theorem il_tag_not {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) {n : Nat} (hn : n < 256)
    (ht : (BitVec.setWidth 8 (img.us.getD h 0#32) == BitVec.ofNat 8 n) = false) : tagOf (.e v) ≠ n := by
  obtain ⟨⟨res, hh⟩, -⟩ := Walk.LiftGo.node_words hok hv
  have h1 : (BitVec.setWidth 8 (img.us.getD h 0#32)).toNat = tagOf (.e v) :=
    (il_tag8u img.us h).trans hh.tag
  intro h2
  rw [h2] at h1
  have : BitVec.setWidth 8 (img.us.getD h 0#32) = BitVec.ofNat 8 n :=
    BitVec.eq_of_toNat_eq (by rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])
  rw [this] at ht
  simp at ht

variable [XHost]

set_option maxHeartbeats 2000000 in
theorem r_notapp {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftBCode.code_go k) (V : Tables2) (mk dd : Nat) (x : GoArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V mk dd x R ra t).Region ((instLiftGoC V mk dd).Outcome dd x R ra t) .notapp := by
  xenter hk
  obtain ⟨hF, hdi, hsi, hbx, hbp, h12, hrax, v, hv, hn1, hn5⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩ := id hF
  obtain ⟨-, hvok, -, -, -, -, -, -, hwl, -, hmo, hsl, -, -⟩ := id hargs
  obtain ⟨-, hvacc, -, -⟩ := id hacc0
  obtain ⟨hrs, hws⟩ := il_stack_top hstk (n := 16) (by lia)
  rw [← hsp] at hrs hws
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  as_aux_lemma =>
    xrun hk
    ·
      have h6 := il_tag_is hiok hv (n := 6) (by lia) (by rw [← il_tag_hdr, ← hrax]; assumption)
      obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .lam ty b := by cases v <;> simp [tagOf] at h6 ⊢
      xcut (.bin ty b)
      · exact ⟨hF, hdi, hsi, hbx, hbp, h12, Or.inl hv⟩
      · exact hm
    ·
      have h7 := il_tag_is hiok hv (n := 7) (by lia) (by rw [← il_tag_hdr, ← hrax]; assumption)
      obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .forallE ty b := by cases v <;> simp [tagOf] at h7 ⊢
      xcut (.bin ty b)
      · exact ⟨hF, hdi, hsi, hbx, hbp, h12, Or.inr hv⟩
      · exact hm
    ·
      have h8 := il_tag_is hiok hv (n := 8) (by lia) (by rw [← il_tag_hdr, ← hrax]; assumption)
      obtain ⟨ty, w, b, rfl⟩ : ∃ ty w b, v = .letE ty w b := by cases v <;> simp [tagOf] at h8 ⊢
      xcut (.lett ty w b)
      · exact ⟨hF, hdi, hsi, hbx, hbp, h12, hv⟩
      · exact hm
    ·
      have h11 := il_tag_is hiok hv (n := 11) (by lia) (by rw [← il_tag_hdr, ← hrax]; assumption)
      obtain ⟨sn, i, e, rfl⟩ : ∃ sn i e, v = .proj sn i e := by cases v <;> simp [tagOf] at h11 ⊢
      xcut .proj
      · exact ⟨hF, hdi, hsi, hbx, hbp, h12, sn, i, e, hv⟩
      · exact hm
    ·
      have h6 := il_tag_not hiok hv (n := 6) (by lia) (by rw [← il_tag_hdr, ← hrax]; assumption)
      have h7 := il_tag_not hiok hv (n := 7) (by lia) (by rw [← il_tag_hdr, ← hrax]; assumption)
      have h8 := il_tag_not hiok hv (n := 8) (by lia) (by rw [← il_tag_hdr, ← hrax]; assumption)
      have h11 := il_tag_not hiok hv (n := 11) (by lia) (by rw [← il_tag_hdr, ← hrax]; assumption)
      have hleaf := il_leaf (vs := x.vs) (c := cOf t) hv hn1 hn5 h6 h7 h8 h11
      simp only [Mem2, Pushed2, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
      rw [ht]
      xnormt
      xrun hk
      xend
      refine il_go_ret (by show s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec + 8#64; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by lia) ?_
      rw [ht, il_region2' _ (by lia) hd64]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (il_post_of x.st x.img x.vi x.gen x.ws
          ⟨?_, hiok, hvok, hvacc, Grow2.refl _, hwl, hmo, hsl, fun k _ _ _ => LiveFrom.refl k x.gen.walk x.ws⟩)))) ?_
      · show ilw x.vs t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st =
          some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, x.st)
        rw [hdi]
        simp only [BitVec.toNat_setWidth]
        rw [Nat.mod_eq_of_lt hh32, Nat.mod_eq_of_lt (by lia)]
        exact hleaf
      · simp only [StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange]
        xsep hm

end ConLecheX86.F2.Prove.F5.InstLiftB.Go
