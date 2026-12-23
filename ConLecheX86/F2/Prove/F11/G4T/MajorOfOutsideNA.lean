import ConLecheX86.F2.Prove.F11.G4T.MajorOfOutsideCuts
import ConLecheX86.F2.Prove.F11.G4T.MajorOfFind
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.Out
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.Out

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf (code code_eq_text)

/-- The names list after one more name: the written prefix grows by the name at its end. -/
theorem names_step (nm old : List (BitVec 32)) (i : Nat) (hi : i < nm.length) (ho : i < old.length)
    (v : BitVec 32) (hv : v = nm.getD i 0#32) :
    (nm.take i ++ old.drop i).set i v = nm.take (i + 1) ++ old.drop (i + 1) := by
  have e1 : old.drop i = old[i] :: old.drop (i + 1) := List.drop_eq_getElem_cons ho
  have e2 : nm.take (i + 1) = nm.take i ++ [nm[i]] := List.take_succ_eq_append_getElem hi
  have e3 : (nm.take i).length = i := by rw [List.length_take]; omega
  have e4 : nm.getD i 0#32 = nm[i] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [e1, e2, hv, e4, List.append_assoc, List.singleton_append]
  have := ConLecheX86.Prove.F5.Spine.set_mid (nm.take i) (old.drop (i + 1)) old[i] nm[i]
  rw [e3] at this
  exact this

theorem nmw_length (T : TierI) [XHost] (a : IArgs T Args) : (nmw T a).length = a.a.p.k := by
  simp [nmw]

theorem nmw_getD (T : TierI) [XHost] (a : IArgs T Args) (j : Nat) (hj : j < a.a.p.k) :
    (nmw T a).getD j 0#32 = lo32 a.a.mw (5 * j) := by
  simp [nmw, List.getD_eq_getElem?_getD, hj]

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

set_option maxHeartbeats 8000000 in
theorem seg_names {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 112 ≤ nd) : SegNames T L nd := by
  intro a R ra t g c kk old
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hfix, hnc, hkok,
    ⟨hbx, hbp, h12, hax, hdi, hcxk, hsi, hold, hroomN, htopN, hall⟩⟩ := hpre
  obtain ⟨⟨-, -, ⟨-, -, -, -, -, -, hshp, hmsn, hmsi, hmsc, hnp, hpf, hpl, hrs, hlive, hmroom⟩, hrep, -, -, hneed, hroom0⟩,
    -⟩ := id hargs
  obtain ⟨hka, hra, ⟨hrh, hrm⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hneed
  have harea' : StackArea a.lo t.regs.rsp.toBitVec := by rw [← hs0]; exact harea
  obtain ⟨hsr, hsw⟩ := harea'.guard (slack := 104) (by omega)
  have e104 : t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec := by
    rw [hsp]; exact BitVec.add_sub_cancel _ _
  rw [e104] at hsr hsw
  have hk32 : a.a.p.k < 2 ^ 32 := by
    have := hshp.2.1
    simp only [ShK, lo32] at this
    rw [← this]; exact BitVec.isLt _
  have hwl : a.a.mw.length = 5 * a.a.p.k := hmsn.1
  have hlen : ((nmw T a).take s.regs.rcx.toBitVec.toNat ++ old.drop s.regs.rcx.toBitVec.toNat).length = a.a.p.k := by
    simp only [List.length_append, List.length_take, List.length_drop, nmw_length, hold]; omega
  by_cases hj : s.regs.rcx.toBitVec.toNat < a.a.p.k
  ·
    have hrun : 5 * s.regs.rcx.toBitVec.toNat + 5 ≤ a.a.mw.length := by omega
    have hrecR : RdOK s.regs.rsi.toBitVec (8 * ((a.a.mw.drop (5 * s.regs.rcx.toBitVec.toNat)).take 5).length) := by
      have e40 : (BitVec.ofNat 64 (40 * s.regs.rcx.toBitVec.toNat)).toNat = 40 * s.regs.rcx.toBitVec.toNat := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      refine RdOK.within hrm ?_
      rw [hsi, bv_add_sub_cancel_left, e40, List.length_take, List.length_drop]
      omega
    have hrec : 0 < ((a.a.mw.drop (5 * s.regs.rcx.toBitVec.toNat)).take 5).length := by
      simp only [List.length_take, List.length_drop]; omega
    have hm4 : (s.regs.rcx.toBitVec * 4#64).toNat = 4 * s.regs.rcx.toBitVec.toNat := by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hib : s.regs.rcx.toBitVec.toNat <
        ((nmw T a).take s.regs.rcx.toBitVec.toNat ++ old.drop s.regs.rcx.toBitVec.toNat).length := by
      rw [hlen]; exact hj
    have hwN : WrOK s.regs.rax.toBitVec
        (4 * ((nmw T a).take s.regs.rcx.toBitVec.toNat ++ old.drop s.regs.rcx.toBitVec.toNat).length) := by
      rw [hlen, hax]
      refine WrOK.within hra.2.2.2 ?_
      have h1 := hroomN.le2
      have h2 := hnc.2.2.2.2.2.1
      have h3 := hfix.2.2.2.1
      have h4 := round8_le (4 * a.a.p.k)
      have h5 := c.rt1.isLt
      rw [BitVec.toNat_sub]
      omega
    have hrc1 : (s.regs.rcx.toBitVec + 1#64).toNat = s.regs.rcx.toBitVec.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hv : BitVec.setWidth 32 (((a.a.mw.drop (5 * s.regs.rcx.toBitVec.toNat)).take 5).getD 0 0#64 >>> 0) =
        (nmw T a).getD s.regs.rcx.toBitVec.toNat 0#32 := by
      rw [nmw_getD T a _ hj, BitVec.ushiftRight_zero, ms_word a.a.mw _ 0 (by omega) hrun, Nat.add_zero]
    simp only [NMem, Recs, IbTargetMajorOf.cells, IbList]
    rw [ms_split (shMembers a.a.hdr) s.regs.rsi.toBitVec a.a.mw s.regs.rcx.toBitVec.toNat hrun hsi, ← hax]
    xrun hk
    ·
      xcut (.names c kk old)
      · refine ⟨⟨hsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hfix, hnc, hkok,
          ⟨hbx, hbp, h12, hax, hdi, ?_, ?_, hold, hroomN, htopN, hall⟩⟩
        · show (s.regs.rcx.toBitVec + 1#64).toNat ≤ a.a.p.k
          rw [hrc1]; omega
        · show s.regs.rsi.toBitVec + 40#64 =
            shMembers a.a.hdr + BitVec.ofNat 64 (40 * (s.regs.rcx.toBitVec + 1#64).toNat)
          rw [hsi, hrc1]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
      · show SepProp.Satisfies (NMem T a R ra t g c kk
          ((nmw T a).take (s.regs.rcx.toBitVec + 1#64).toNat ++ old.drop (s.regs.rcx.toBitVec + 1#64).toNat)
          s.regs.rsp.toBitVec) _
        rw [names_step (nmw T a) old _ (by rw [nmw_length]; exact hj) (by rw [hold]; exact hj) _ hv] at hm
        rw [hrc1]
        simp only [NMem, Recs, IbTargetMajorOf.cells, IbList]
        rw [ms_split (shMembers a.a.hdr) s.regs.rsi.toBitVec a.a.mw s.regs.rcx.toBitVec.toNat hrun hsi, ← hax]
        xsep hm
      · show 2 ^ 67 + (a.a.p.k - (s.regs.rcx.toBitVec + 1#64).toNat) < 2 ^ 67 + (a.a.p.k - s.regs.rcx.toBitVec.toNat)
        rw [hrc1]; omega
    ·
      have heq : s.regs.rcx.toBitVec = s.regs.rdi.toBitVec := by assumption
      exfalso
      have := congrArg BitVec.toNat heq
      omega
  ·
    have hrk : s.regs.rcx.toBitVec.toNat = a.a.p.k := by omega
    have hl : (nmw T a).take s.regs.rcx.toBitVec.toNat ++ old.drop s.regs.rcx.toBitVec.toNat = nmw T a := by
      rw [hrk, List.take_of_length_le (Nat.le_of_eq (nmw_length T a)), List.drop_of_length_le (Nat.le_of_eq hold), List.append_nil]
    xrun hk
    ·
      have hne : (s.regs.rcx.toBitVec == s.regs.rdi.toBitVec) = false := by assumption
      exfalso
      simp only [beq_eq_false_iff_ne, ne_eq] at hne
      exact hne (BitVec.eq_of_toNat_eq (hrk.trans hdi.symm))
    · xcut (.any c kk kk.σ)
      · refine ⟨⟨hsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hfix, hnc, hkok,
          ⟨hbx, hbp, h12, ?_, hroomN, htopN, hall, ?_, hkok.2.2.2.1⟩⟩
        · show (0#64).toNat ≤ c.n
          simp
        · show ((g.args.take c.n).take (0#64).toNat).anyM (@nestOcc RState T.I a.a.p.memberNames 0 0) kk.σ =
            .ok (false, kk.σ)
          simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, List.anyM]
          rfl
      · rw [hl] at hm
        exact hm
      · show 2 ^ 66 + (c.n - (0#64).toNat) < 2 ^ 67 + (a.a.p.k - s.regs.rcx.toBitVec.toNat)
        have := hnc.2.2.2.1
        simp only [BitVec.toNat_ofNat]
        omega

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.Out
