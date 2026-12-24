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

/-! ## The definition's own record -/

set_option maxHeartbeats 4000000 in
include hk hP hB hrec hargs hacc hal in
/-- The record has no level parameter; the slot of the pinned type and the area of the equations. -/
theorem r_stored (g : A.G) (fw : List (BitVec 64)) :
    (cuts A F x cv v N L R ra t).Region ((byteOpCR A F).Outcome 0 x R ra t) (.stored g fw) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept⟩, hbx, h12, hmid, hfw, hE⟩ := hpre
  obtain ⟨h14t, h15t, ⟨-, hk32, ⟨hkn, hshape, hrecat, hreclive⟩, -, -, -⟩, -, hneed⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, hsa⟩ := hacc
  change x.lo.toNat + 2048 ≤ t.regs.rsp.toBitVec.toNat at hneed
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  obtain ⟨hsa8, hstk8, hrsp, hwsp, hal0, h1936, hroom⟩ := mid_stack hsp hsa hneed hal
  have ho3 := hmid.o3
  rw [hrec] at hrecat
  obtain ⟨-, ⟨hnm, hlps, hty⟩, hvv, -⟩ := hrecat
  have hdw : 4 * x.a.1.k + 4 ≤ x.d.dw.length := by obtain ⟨h1, h2, h3⟩ := hshape; lia
  have hsh : BitVec.ofNat 64 x.a.1.k <<< 5 = BitVec.ofNat 64 (32 * x.a.1.k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; lia
  have hlpsL := A.lps_at x.S x.B x.d _ cv.lps hshape hlps
  have hrd4 := A.lps_rd _ _ _ _ _ hlpsL hA hdacc
  have hcnt := A.lps_len _ _ _ _ _ hlpsL
  obtain ⟨hncap, hdwl, hcap, hbwl, htop, hbbt, hdbt⟩ := id hshape
  have hw1 : (x.d.dw.getD (4 * x.a.1.k + 1) 0#64).toNat / 2 ^ 32 ≤ x.d.top := by
    have := hlps.1; lia
  have hdbS : X86WP.RdOK (s.regs.r14.toBitVec + 1080#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.within_wr hdacc.1 (by rw [X86WP.bv_add_sub_cancel_left]; decide)
  have hbbS : X86WP.RdOK (s.regs.r14.toBitVec + 1112#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.within_wr hdacc.1 (by rw [X86WP.bv_add_sub_cancel_left]; decide)
  have hD : s.regs.rbx.toBitVec <<< 5 = BitVec.ofNat 64 (32 * x.a.1.k) := by rw [hbx, hsh]
  have hrd12 : X86WP.RdOK (x.d.db + s.regs.rbx.toBitVec <<< 5 + 12#64) 4 := by
    rw [hD]
    refine X86WP.RdOK.within hdacc.2.1 ?_
    rw [show x.d.db + BitVec.ofNat 64 (32 * x.a.1.k) + 12#64 - x.d.db = BitVec.ofNat 64 (32 * x.a.1.k) + 12#64 by
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  obtain ⟨w1, hw1e⟩ : ∃ w : BitVec 32, w = (x.d.dw.getD (4 * x.a.1.k + 1) 0#64 >>> (8 * 4)).setWidth 32 := ⟨_, rfl⟩
  have hLa : x.d.bb + BitVec.setWidth 64 w1 <<< 3 =
      x.d.bb + BitVec.ofNat 64 (8 * ((x.d.dw.getD (4 * x.a.1.k + 1) 0#64).toNat / 2 ^ 32)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have h2 := (x.d.dw.getD (4 * x.a.1.k + 1) 0#64).isLt
    subst hw1e
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    lia
  rw [← hLa] at hlpsL hrd4
  have hH : VHeldR A x.S x.B x.σ g := by
    have h := hmem
    simp only [ACellsR] at h
    exact vheld_ofR A h (by xent)
  obtain ⟨hs, F0, hV0, hpo, hra, -, -, hcx⟩ := slots_of hP hmid.lo hH
  have ha1 : X86WP.RdOK (s.regs.r14.toBitVec + 14988#64) 4 := ac_slot (hra hA) 1699 (by decide) (by rw [h14S])
  have ha2 : X86WP.RdOK (s.regs.r14.toBitVec + 14992#64) 4 := ac_slot (hra hA) 1700 (by decide) (by rw [h14S])
  have ha3 : X86WP.RdOK (s.regs.r14.toBitVec + 14984#64) 4 := ac_slot (hra hA) 1698 (by decide) (by rw [h14S])
  have hN := hmid.nN
  have h12n : (BitVec.setWidth 32 s.regs.r12.toBitVec).toNat = x.a.2 := by
    rw [h12]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  xrunH hk
  refine wpS_rd (s.regs.r14.toBitVec + 1080#64) .W64 x.d.db (by rw [h14S]; exact rd_db (by xent)) (fun hr => ?_)
  xrunH hk
  clear hr
  refine wpS_rd (x.d.db + s.regs.rbx.toBitVec <<< 5 + 12#64) .W32 w1 (by
    rw [hw1e]
    exact rd_dw (by xent) (4 * x.a.1.k + 1) (by lia) 4 .W32 (by decide) (by rw [hD]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hr => ?_)
  xrunH hk
  clear hr
  refine wpS_rd (s.regs.r14.toBitVec + 1112#64) .W64 x.d.bb (by rw [h14S]; exact rd_bb (by xent)) (fun hr => ?_)
  xrunH hk
  clear hr
  refine wpS_rd (x.d.bb + BitVec.setWidth 64 w1 <<< 3) .W32 (BitVec.ofNat 32 cv.lps.length)
    (rd_cnt (by xent) hlpsL) (fun hr => ?_)
  xrunH hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 (by first | rfl | exact hdf) hkept, by xdrop hm⟩
  rename_i hz
  clear hr
  have hlps0 : cv.lps = [] := by
    have h := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_ofNat] at h
    exact List.eq_nil_of_length_eq_zero (by lia)
  have hslot : ∀ j, tySlot x.a.2 = j → (stOR A x.σ).decodeE (hs.getD j 0#32).toNat = some (byteOpTy N) := by
    intro j hj
    have h := hpo.exprC hcx (hB.ty _ ho3)
    rw [hj, ← hN] at h
    exact h
  refine wpS_rd (s.regs.r14.toBitVec + 14988#64) .W32 (hs.getD 1699 0#32)
    (rd_slot hpo hV0 1699 (by decide) (by rw [h14S]) (by simp only [ACellsR]; xent)) (fun hr => ?_)
  xrunH hk
  ·
    rename_i hz0
    have ho : x.a.2 = 0 := by
      have h := congrArg BitVec.toNat hz0
      rw [h12n] at h; exact h
    xcut (.typ g fw)
    · refine ⟨⟨hsp, h14, h15, by first | rfl | exact hdf, hkept⟩, by show x.d.db + _ = _; rw [hD], ?_, hmid, hfw, hE,
        hlps0, hslot 1699 (by rw [ho]; rfl)⟩
      rw [ho]
    · xsep hm
  rename_i hn0
  have ho0 : x.a.2 ≠ 0 := by
    intro h
    apply beq_eq_false_iff_ne.1 hn0
    apply BitVec.eq_of_toNat_eq
    rw [h12n, h]; rfl
  clear hr
  refine wpS_rd (s.regs.r14.toBitVec + 14992#64) .W32 (hs.getD 1700 0#32)
    (rd_slot hpo hV0 1700 (by decide) (by rw [h14S]) (by simp only [ACellsR]; xent)) (fun hr => ?_)
  xrunH hk
  ·
    rename_i hz1
    have ho : x.a.2 = 1 := by
      have h := congrArg BitVec.toNat hz1
      rw [h12n] at h; exact h
    xcut (.typ g fw)
    · refine ⟨⟨hsp, h14, h15, by first | rfl | exact hdf, hkept⟩, by show x.d.db + _ = _; rw [hD], ?_, hmid, hfw, hE,
        hlps0, hslot 1700 (by rw [ho]; rfl)⟩
      rw [ho]
    · xsep hm
  rename_i hn1
  have ho1 : x.a.2 ≠ 1 := by
    intro h
    apply beq_eq_false_iff_ne.1 hn1
    apply BitVec.eq_of_toNat_eq
    rw [h12n, h]; rfl
  clear hr
  refine wpS_rd (s.regs.r14.toBitVec + 14984#64) .W32 (hs.getD 1698 0#32)
    (rd_slot hpo hV0 1698 (by decide) (by rw [h14S]) (by simp only [ACellsR]; xent)) (fun hr => ?_)
  xrunH hk
  ·
    have ho : x.a.2 = 2 := by lia
    xcut (.typ g fw)
    · refine ⟨⟨hsp, h14, h15, by first | rfl | exact hdf, hkept⟩, by show x.d.db + _ = _; rw [hD], ?_, hmid, hfw, hE,
        hlps0, hslot 1698 (by rw [ho]; rfl)⟩
      rw [ho]
    · xsep hm

end Regions

end ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
