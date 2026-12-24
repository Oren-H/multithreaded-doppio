import ConLecheX86.F2.Prove.Walk.WkOwnAt
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.F2.Prove.Walk.WkFullAsk
import ConLecheX86.F2.Prove.F7.LeafGoProof
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Wn (NumSt Place)

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.Leaf

variable [XHost]

theorem r_inq {k : Nat} (hk : XInfixAt code k) (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c1 : NumSt) (i : Place) (j : Nat) :
    (cuts2 N x R ra t).Region (GoFin N x R ra t) (.inq c1 i j) := by
  xenter hk
  obtain ⟨hnode, hr10, hne⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hstatic, hdi, hcx, hdx, hmk⟩ := id hnode
  obtain ⟨hargs, hacc, hal, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, ⟨himg, hdec, hbok, hok, hN1, hseen, hlim⟩, ⟨hwl, hwb, n, hn16, hn0, hq⟩, hlo32, hmd⟩ := id hargs
  obtain ⟨hB, hT4, hna, hWs, hWq, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  dsimp only [MachineData.noMem] at hB hWs hSA
  have hj : j ≤ n := Nat.le_of_not_lt fun h => hne n h hn0
  have hj17 : j < 17 := by omega
  have hwf := himg.wf2
  have har := himg.arena
  have hlen := har.len
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Kept.Fresh.viewE_of_decodeE hdec
  obtain ⟨hs1, hs2⟩ := F2.Prove.F11.viewE_span hwf har hv
  have hwu := ConLecheX86.Model.Node.words_le_units (.e v)
  have hw3 := ConLecheX86.Prove.F11.words_e_ge v
  have hcap := hwf.cap_le
  try simp only [Handle] at hdi heN hs1 hs2
  have he32 : x.e < 2 ^ 32 := by simp only [Handle]; omega
  have hix : x.e + 1 ≤ x.img.us.length := by simp only [Handle]; omega
  have hdi32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hdi]; exact he32
  have hdix : s.regs.rdi.toBitVec.toNat + 1 ≤ x.img.us.length := by rw [hdi]; exact hix
  have hRB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hB
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hsp]
    have := hSA.guard (slack := 0) (by have := hSA.1; omega)
    simpa using this.1
  have hidx : (s.regs.rdi.toBitVec * 4#64).toNat / 4 = x.e := by
    rw [BitVec.toNat_mul, ← hdi]; simp only [BitVec.toNat_ofNat]; omega
  have hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 x.e := by
    apply BitVec.eq_of_toNat_eq; rw [hdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le he32 (by decide))]
  have hqr : RdOK (s.regs.r10.toBitVec + 12582912#64) 8 := by rw [hr10]; exact RdOK.of_wr (q_ok hWq hj17)
  have hrdq : ∀ P Fr : SepProp, (P ⊢ (x.wb ↦₆₄* x.ws) ∗ Fr) → MemRd (Satisfies P) (s.regs.r10.toBitVec + 12582912#64) .W64 (qKey x.ws j) :=
    fun P Fr h => by rw [hr10]; exact qrd h hwl hj17
  simp only [GoMem, FrQ, QArea]
  rw [← h15, ← hsp]
  refine wpS_label ?_
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrdq _ _ (by xent)) hqr)) WrM.reg64 ?_
  xnorm
  generalize hK : qKey x.ws j = K
  xrun hk
  ·
    rename_i hc hz
    have hK0 : K ≠ 0#64 := by simpa using hz
    xcut (Cut2.inq c1 i (j + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hstatic, hdi, hcx, hdx, hmk⟩, ?_, fun k hk => ?_⟩
      · show s.regs.r10.toBitVec + 16#64 = _
        rw [hr10, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_succ]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
        · exact hne k h
        · rw [hK]; exact hK0
    · simp only [GoMem, FrQ, QArea]
      rw [← h15, ← hsp]
      xsep hm
    · omega
  ·
    simp only [ConLecheX86.F2.Prove.F11.KWalkCells]
    refine ConLecheX86.F2.Prove.F11.wpS_fullWay (c := c1) (F := ?Ff) (S := t.regs.r14.toBitVec) (by show s.regs.r14.toBitVec = _; rw [h14]) hT4 ?hFf (fun f => ?_) (fun f => ?_)
    case hFf => xent
    · refine leaf_exit (x := x) (R := FrQ x t R) (ra := ra) (b := x.b) (c := c1) (fun st h => Or.inl (Or.inr h)) h14 h15 hdf hkept ⟨hbok, hmk.ok, hmk.same⟩ ?_
      simp only [GoMem, FrQ, QArea, ConLecheX86.F2.Prove.F11.KWalkCells]
      rw [← h15, ← hsp]
      xent
    xrun hk
    xcut (Cut2.enter c1 i)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hstatic, hdi, hcx, hdx, hmk⟩, ?_⟩
      show _ = hdrAt x.img.us x.e
      unfold hdrAt
      rw [hdi]; rfl
    · simp only [GoMem, ConLecheX86.F2.Prove.F11.KWalkCells, FrQ, QArea]
      rw [← h15, ← hsp]
      xsep hm
    · omega
  ·
    rename_i hc
    xend
    have hjn : j < n := by
      rcases Nat.lt_or_eq_of_le hj with h | rfl
      · exact h
      · exfalso
        rw [← hc, ← hK, hn0] at hdi
        exact absurd hdi (Nat.ne_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hs1))
    obtain ⟨e', he', h32, hD⟩ := hq j hjn
    have hee : e' = x.e := by
      have h := congrArg BitVec.toNat (he'.symm.trans (hK.trans hc))
      rw [hdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h32 (by decide))] at h
      exact h
    rw [hee] at hD
    refine go_ret x.b c1 ?_ hdf hsaved hkept ⟨hbok, ConLecheX86.Prove.F7.IotaB.Leaf.Grows.refl _ _ _, by rw [hmd]; exact Known.done hD x.b, hmk.ok, hmk.same, hmk.seen, hmk.keep⟩ ?_
    · xnormt; rw [hsp]
    · simp only [GoMem, FrQ, QArea]
      rw [← h15, ← hsp]
      xsep hm

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
