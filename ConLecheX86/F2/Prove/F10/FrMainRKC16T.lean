import ConLecheX86.Prove.F10.FrMainRKC16
import ConLecheX86.F2.Prove.F10.FrMainTwinC16
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F1.PgView

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16 ConLecheX86.F2.Prove.F1.PgView
open ConLecheX86.Prove.F1.PsView (nilBytes LineAt LinesAt)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs biInitC BiCells NameW2)
open ConLecheX86.Prove.F10.BiInit (HCells RoCells HRel boolW)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec nflag KeyFlags)
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.F2.Prove.F10.PrepC16 (prPrepC)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)

namespace ConLecheX86.F2.Prove.F10.FrMainC16.Twin
open_if_ns ConLecheX86.Prove.F10.FrMainC16.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.FrMainC16
open ConLecheX86.F2.Prove.F10.FrMain (b0 b1 b1f b2 b3 code)

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- The key loop's head: record `rcx` is an IND record whose BLOCK header has no TYPE (`nT = 0`): the give-up;
otherwise on to the flag check (`fr_main__flag`) with record `rcx` `KeyOK`. -/
theorem r_key' {T : BiTabs} {F : RestFam} {room : Room} {H : HoistSpec} {HK : H.Img → H.Img → Prop} {preB : List (BitVec 8)} {k : Nat}
    (hk : XInfixAt code k) (D : Nat)
    (x : Args T F H) (R : SepProp) (ra : Int64) (t : MachineData) (g : G1 T F) :
    (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.cutsT room preB D x R ra t).Region ((ConLecheX86.F2.Prove.F10.FrMainC16.Twin.frMainCT T F room H preB HK).Outcome (D + 16) x R ra t) (.key g) := by
  xenter hk
  obtain ⟨⟨hsp, hal, hsaved, hdf, hkept, hstk, hret8, hargs, hacc, hD'⟩, hM, hrax, hrcx, hjs, hks⟩ := hpre
  obtain ⟨hrun, hs0, hst0, hpok, hpacc, hhr, hn5, hsz5, hdec, hnm, hkp⟩ := hM
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hio, ⟨hvo, hflo⟩, ⟨⟨hdo, hwo⟩, hfo⟩⟩ := hpok
  obtain ⟨hsa, hva, hia1, ⟨hda1, hfa1⟩⟩ := hpacc
  have hS := hda1.1
  have hDw : WrOK (F.d g.wi).db (8 * (F.d g.wi).dw.length) := hda1.2.1
  have hBw : WrOK (F.d g.wi).bb (8 * (F.d g.wi).bw.length) := hda1.2.2
  have hdl : (F.d g.wi).dw.length = 4 * (F.d g.wi).cap := hdo.dlen
  have hcap : (F.d g.wi).n ≤ (F.d g.wi).cap := hdo.nle
  have hs' : s = { s with regs := { s.regs with
      rax := ⟨(F.d g.wi).db + BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat)⟩ } } := by
    rw [← hrax]
  simp only [ConLecheX86.Prove.F10.FrMainC16.fr, body, BiCells, HCells, RoCells, StoreCells2, IdCells, DeclCells, Fixed, OrderCells]
  refine wpS_congr hs' ?_
  have hsz : (F.d g.wi).n = (#[] ++ g.p1.decls).size := hdo.size
  have e0 : (#[] ++ g.p1.decls) = g.p1.decls := by simp
  have hdo' : DeclsOK g.p1.decls (F.d g.wi) := e0 ▸ hdo
  have hc : s.regs.rcx.toBitVec.toNat < g.p1.decls.size := by lia
  have hrec := hdo'.recs _ hc
  have hbl := hdo'.blen
  have htl := hdo'.tle
  have hb32 := hdo'.bcap32
  have i0 : (BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat)).toNat / 8 = 4 * s.regs.rcx.toBitVec.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia
  generalize hb : (F.d g.wi).db = b at hDw ⊢
  have i3 : (b + BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat) + 24#64 - b).toNat / 8 =
      4 * s.regs.rcx.toBitVec.toNat + 3 := by
    have e : b + BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat) + 24#64 - b =
        BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat + 24) := by
      rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat) = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia
  have i3' : (BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat) + 24#64).toNat / 8 =
      4 * s.regs.rcx.toBitVec.toNat + 3 := by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia
  conv => arg 1; unfold b1
  apply wpS_label
  xstep
  case h.hf.h.h =>
    rename_i h6
    simp only [i0, i3, i3'] at h6 ⊢
    have h6' : ((F.d g.wi).dw.getD (4 * s.regs.rcx.toBitVec.toNat) 0#64).toNat % 256 = 6 := by
      have := congrArg BitVec.toNat h6
      simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] using this
    obtain ⟨block, nP, hr, hblk⟩ := rk_ind hrec h6'
    have hblk' := hblk
    obtain ⟨nT, nC, nR, hT, hC, hR, hlen, hw, -, htop, -⟩ := hblk'
    generalize hW : (F.d g.wi).dw.getD (4 * s.regs.rcx.toBitVec.toNat + 3) 0#64 = W at hblk hw htop ⊢
    xrun hk
    ·
      rename_i _ hnz
      have iW : (W * 8#64).toNat / 8 = W.toNat := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
      rw [iW] at hnz
      have hnt : ((F.d g.wi).bw.getD W.toNat 0#64).toNat % 2 ^ 16 ≠ 0 := by
        intro h0; apply absurd hnz; simp only [beq_eq_false_iff_ne, ne_eq, Decidable.not_not]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
      have hkc : KeyOK g.p1.decls[s.regs.rcx.toBitVec.toNat] := by rw [hr]; exact rk_keyOK_ind hblk hnt
      xcut (.flag g)
      · refine ⟨⟨hsp, hal, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hstk, hret8, hargs, hacc, hD'⟩,
          ⟨hrun, hs0, hst0, ⟨hio, ⟨hvo, hflo⟩, ⟨⟨hdo, hwo⟩, hfo⟩⟩, ⟨hsa, hva, hia1, ⟨hda1, hfa1⟩⟩, hhr, hn5, hsz5, hdec,
            hnm, hkp⟩, by rw [hb], hrcx, hjs, ?_⟩
        intro j hj hle
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · exact hks j hj hlt
        · subst heq; exact hkc
      · simp only [ConLecheX86.Prove.F10.FrMainC16.fr, body, BiCells, HCells, RoCells, StoreCells2, IdCells, DeclCells, Fixed, OrderCells]
        rw [hb]
        xsep hm
      · lia
    ·
      intro m hm
      have hm' := any_frame hm
      repeat (first
        | exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.fm_end' ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept hm'))
        | replace hm' := any_absorb hm')
  case ht =>
    rename_i hne
    simp only [i0] at hne ⊢
    have hne' : ((F.d g.wi).dw.getD (4 * s.regs.rcx.toBitVec.toNat) 0#64).toNat % 256 ≠ 6 := by
      intro h0; apply absurd hne; simp only [beq_eq_false_iff_ne, ne_eq, Decidable.not_not]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
    have hkc := rk_keyOK_ne hrec hne'
    xcut (.flag g)
    · refine ⟨⟨hsp, hal, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hstk, hret8, hargs, hacc, hD'⟩,
        ⟨hrun, hs0, hst0, ⟨hio, ⟨hvo, hflo⟩, ⟨⟨hdo, hwo⟩, hfo⟩⟩, ⟨hsa, hva, hia1, ⟨hda1, hfa1⟩⟩, hhr, hn5, hsz5, hdec,
          hnm, hkp⟩, by rw [hb], hrcx, hjs, ?_⟩
      intro j hj hle
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact hks j hj hlt
      · subst heq; exact hkc
    · simp only [ConLecheX86.Prove.F10.FrMainC16.fr, body, BiCells, HCells, RoCells, StoreCells2, IdCells, DeclCells, Fixed, OrderCells]
      rw [hb]
      xsep hm
    · lia

end ConLecheX86.F2.Prove.F10.FrMainC16.Twin
