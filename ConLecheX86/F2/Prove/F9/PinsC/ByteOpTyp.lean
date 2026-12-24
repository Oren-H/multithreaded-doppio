import ConLecheX86.F2.Prove.F9.PinsC.ByteOpTower

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F1.Decl (DeclCells DeclRd)
open ConLecheX86.F2.Gen.HideBV
open ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify (stack_layout)
open ConLecheX86.Prove.F9.PinsC.NatOpCertify (region_words wpS_ent nodeE_of_decodeE)

namespace ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

variable [XHost]

section Regions

variable {A : ArmsIR} {F : Wk → EnvV → CInfoH → WM A.C.CS Unit} {T : Tables2} {k : Nat} (hk : XInfixAt code k)
  (hP : PinsCIR A T) (hB : ByteFacts) (hFL : NatOpCertify.FvLiftQ A)
  (hBA : (byteArrC T).Meets 0 (Kraken.Labels.label! "byte_arr_ok"))
  (x : AArgsR A (RecK × Nat)) (cv : CValH) (v : Handle) (N : Name)
  (L : List (Expr × Expr)) (hN : N = byteOpNames.getD x.a.2 .anonymous) (hL : L = byteOpEquations 0 N) (hh : ReducibilityHint)
  (hrec : x.a.1.r = .defnDecl cv v hh)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (byteOpCR A F).args x t) (hacc : (byteOpCR A F).acc x t)
  (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

set_option maxHeartbeats 4000000 in
include hk hP hB hL hrec hargs hacc hal in
theorem r_typ (g : A.G) (fw : List (BitVec 64)) :
    (cuts A F x cv v N L R ra t).Region ((byteOpCR A F).Outcome 0 x R ra t) (.typ g fw) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept⟩, hbx, h13, hmid, hfw, hE, hlps0, htyp⟩ := hpre
  obtain ⟨h14t, h15t, ⟨-, hk32, ⟨hkn, hshape, hrecat, hreclive⟩, -, -, -⟩, -, hneed⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, hsa⟩ := hacc
  change x.lo.toNat + 2048 ≤ t.regs.rsp.toBitVec.toNat at hneed
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  obtain ⟨hsa8, hstk8, hrsp, hwsp, hal0, h1936, hroom⟩ := mid_stack hsp hsa hneed hal
  have ho3 := hmid.o3
  have hN := hmid.nN
  rw [hrec] at hrecat hreclive
  obtain ⟨-, ⟨hnm, hlps, hty⟩, hvv, -⟩ := hrecat
  have hdw : 4 * x.a.1.k + 4 ≤ x.d.dw.length := by obtain ⟨h1, h2, h3⟩ := hshape; lia
  obtain ⟨hncap, hdwl, hcap, hbwl, htop, hbbt, hdbt⟩ := id hshape
  have hrd16 : X86WP.RdOK (s.regs.rbx.toBitVec + 16#64) 4 := by
    rw [hbx]
    refine X86WP.RdOK.within hdacc.2.1 ?_
    rw [show x.d.db + BitVec.ofNat 64 (32 * x.a.1.k) + 16#64 - x.d.db = BitVec.ofNat 64 (32 * x.a.1.k) + 16#64 by
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hH : VHeldR A x.S x.B x.σ g := by
    have h := hmem
    simp only [ACellsR] at h
    exact vheld_ofR A h (by xent)
  obtain ⟨hs, F0, hV0, hpo, hra, -, -, hc0⟩ := slots_of hP hmid.lo hH
  have hea := hB.area hpo hc0 ho3
  rw [← hN, ← hL] at hea
  obtain ⟨hn7, hcount, -⟩ := hea
  obtain ⟨w2, hw2e⟩ : ∃ w : BitVec 32, w = (x.d.dw.getD (4 * x.a.1.k + 2) 0#64 >>> (8 * 0)).setWidth 32 := ⟨_, rfl⟩
  have hw2n : w2.toNat = cv.type := by
    have htl : cv.type < 2 ^ 32 := A.live_lt hreclive.1.2.1
    have h2 := (x.d.dw.getD (4 * x.a.1.k + 2) 0#64).isLt
    rw [hw2e, ← hty]
    simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.toNat_setWidth]
  refine wpS_rd (s.regs.rbx.toBitVec + 16#64) .W32 w2 (by
    rw [hw2e]
    exact rd_dw (by xent) (4 * x.a.1.k + 2) (by lia) 0 .W32 (by decide) (by rw [hbx]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hr => ?_)
  xrunH hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 (by first | rfl | exact hdf) hkept, by xdrop hm⟩
  rename_i hz
  clear hr
  have hty0 : (stOR A x.σ).decodeE cv.type = some (byteOpTy N) := by
    rw [← hw2n, ← hz]; exact htyp
  have hr13 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec) =
      BitVec.ofNat 64 (14336 + 64 * (7 + x.a.2)) := by
    rw [h13]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hea2 : s.regs.r14.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec) =
      x.S + BitVec.ofNat 64 (8192 + 4 * eqnBase (7 + x.a.2)) := by
    rw [hr13, h14S]; congr 2; simp only [eqnBase]; lia
  have hac : X86WP.RdOK (s.regs.r14.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)) 4 :=
    ac_slot (hra hA) (eqnBase (7 + x.a.2)) (by simp only [eqnBase]; lia) hea2
  obtain ⟨c0, hc0e⟩ : ∃ c : BitVec 32, c = hs.getD (eqnBase (7 + x.a.2)) 0#32 := ⟨_, rfl⟩
  have hc0 : c0.toNat = L.length := by rw [hc0e]; exact hcount
  refine wpS_rd (s.regs.r14.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)) .W32 c0 (by
    rw [hc0e]
    exact rd_slot hpo hV0 (eqnBase (7 + x.a.2)) (by simp only [eqnBase]; lia) hea2
      (by simp only [ACellsR]; xent)) (fun hr => ?_)
  obtain ⟨wv, hwv⟩ := nodeE_of_decodeE (Option.isSome_iff_exists.mp hreclive.2.2).choose_spec
  xrunH hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept, by xdrop hm⟩
  · xcut (.subst x.σ g [] fw)
    · refine ⟨⟨hsp, h14, h15, by first | rfl | exact hdf, hkept, hbx, by rw [← hr13, ← h14S]⟩,
        ⟨ho3, hN, hmid.wf, hmid.dN, hE, hlps0, hty0, rfl, hmid.grows, hmid.lo, hmid.fv⟩, rfl, ?_, Nat.zero_le _,
        subInvL_start _ _ _ _, by intro p hp; simp at hp, ⟨hfw, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, ⟨wv, hwv⟩⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hc0]
    · xsep hm
    · decide

end Regions

end ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
