import ConLecheX86.F2.Prove.F11.Blk.ReadBlockCuts2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockModel2
import ConLecheX86.F2.Prove.F11.Blk.RbHeap2
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Store.WordsAt2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC)

namespace ConLecheX86.F2.Prove.F11.Blk.RbCut
open_if_ns ConLecheX86.Prove.F11.Blk.RbCut ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-- A list of nine words is its explicit nine elements. -/
theorem ine_nine (l : List (BitVec 64)) (h : l.length = 9) :
    l = [l.getD 0 0#64, l.getD 1 0#64, l.getD 2 0#64, l.getD 3 0#64, l.getD 4 0#64, l.getD 5 0#64,
      l.getD 6 0#64, l.getD 7 0#64, l.getD 8 0#64] := by
  match l, h with
  | [_, _, _, _, _, _, _, _, _], _ => rfl

theorem ine_r12 (b hw : BitVec 64) :
    b + (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 hw)) +
        BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (hw >>> 16)))) * 32#64 + 8#64 =
      b + BitVec.ofNat 64 (8 * (1 + 4 * (hw.toNat % 2 ^ 16) + 4 * (hw.toNat / 2 ^ 16 % 2 ^ 16))) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod]
  have hx : hw.toNat % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have hy : hw.toNat / 65536 % 65536 < 65536 := Nat.mod_lt _ (by decide)
  generalize hw.toNat % 65536 = x at *
  generalize hw.toNat / 65536 % 65536 = y at *
  lia

theorem ine_rbp (x : BitVec 64) (n : Nat) (h : (BitVec.setWidth 32 x).toNat = n) :
    BitVec.setWidth 64 (BitVec.setWidth 32 x) = BitVec.ofNat 64 (n - 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, h, Nat.sub_zero, BitVec.toNat_ofNat]

section Region
variable [XHost] (T : TierI) (nd : Nat)

attribute [local xnorm] List.getD_cons_succ List.getD_cons_zero List.set_cons_succ List.set_cons_zero
  List.length_cons List.length_nil

set_option maxHeartbeats 8000000 in
theorem r_msEnd {k : Nat} (hk : XInfixAt RbCode.code k) (a : IArgs T RbA) (R : SepProp) (ra : Int64)
    (t : MachineData) (w : W T) :
    (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.msEnd w) := by
  xenter hk
  have hfx := hpre.toFx
  have hargs := hpre.ent.1
  have hacc := hpre.ent.2
  simp only [readBlockIC, ibC, rbSig, RbA.regs] at hargs hacc
  obtain ⟨-, -, ⟨⟨-, -, -, hnPd, hblk, htop, hbbw, -⟩, -⟩, -, -, -, hneed, -⟩ := hargs
  obtain ⟨-, hroomacc, -, hsa⟩ := hacc
  have hTn := t.regs.rsp.toBitVec.isLt
  have hspT : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 := by rw [hpre.sp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ⟨hr72, hw72⟩ := StackArea.guard (slack := 72) hsa (by lia)
  rw [← hspT, show 72 + 8 = 80 from rfl] at hr72 hw72
  have hnT16 : a.a.nT < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hnC16 : a.a.nC < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hnR16 : a.a.nR < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hnT0 := hfx.nT0
  have hfit := hfx.fit
  have hroom := hfx.room.le2
  have hround : 4 * a.a.nT ≤ round8 (4 * a.a.nT) := by unfold round8; lia
  have hWr := hroomacc.2.2.2
  have hrbx := hpre.rbx
  have hhdr := hpre.hdr
  have hmwl : w.mw.length = 5 * a.a.nT := hpre.ms.1
  have hWh : WrOK s.regs.rbx.toBitVec 72 := by
    rw [hrbx]; have := hWr.sub 0 72 (by lia); simpa using this
  have hRh : RdOK s.regs.rbx.toBitVec 72 := RdOK.of_wr hWh
  have hRm : RdOK (msA a) 40 := by
    have := hWr.sub 72 40 (by lia); exact RdOK.of_wr this
  have hh9 := ine_nine w.hdr hhdr.len
  rw [hhdr.ms, hhdr.cs, hhdr.rs] at hh9
  simp only [MemL, Frm, Core, RecsM, rbSig, Blk.cells, IbList] at hmem ⊢
  rw [hh9, ← hrbx, show 48 * a.a.nR = 8 * (6 * a.a.nR) by lia] at hmem ⊢
  refine RbHeap.wpS_words (a := rsA a) (n := 6 * a.a.nR) (by xent) (by lia) (fun rw0 hrw0 => ?_)
  have hcvl : (cvTs a).length = a.a.nT := (parts_len hblk).1
  obtain ⟨cv0, cs, hc⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by lia : 0 < (cvTs a).length))
  have hcv0 : (cvTs a)[0]? = some cv0 := by rw [hc]; rfl
  have hl0 : lps0 a = cv0.levelParams := by simp only [lps0, hc, List.head?_cons, Option.map_some, Option.getD_some]
  have hms0 := hpre.ms.2 0 cv0 (by lia) hcv0
  xrun hk
  xcut (.rs 0 { w with
    hdr := [w.hdr.getD 0 0#64, w.hdr.getD 1 0#64, w.hdr.getD 2 0#64, w.hdr.getD 3 0#64, w.mw.getD 3 0#64,
      w.hdr.getD 5 0#64, msA a, csA a, rsA a]
    rw := rw0 })
  · refine
      { toFx := { hfx with }, le := Nat.zero_le _, rbp := ?_, r12 := ?_, r13 := ?_, rbx := hpre.rbx,
        hdr := ?_, ms := hpre.ms, nm := hpre.nm, rs := ?_ }
    · exact ine_rbp _ _ hhdr.nr
    · show _ = recA a 0
      simp only [recA, recW, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      rw [hpre.r13]
      exact ine_r12 _ _
    · show rsA a = rsA a + BitVec.ofNat 64 (48 * 0)
      simp
    · refine
        { toHdrA :=
            { len := rfl, k := hhdr.k, nc0 := hhdr.nc0, nr := hhdr.nr, np := hhdr.np, blk := hhdr.blk, ms := rfl,
              cs := rfl, rs := rfl },
          lps := ?_ }
      show a.a.b.LpsL (w.mw.getD 3 0#64) (lps0 a)
      rw [hl0]
      exact hms0.lps
    · exact ⟨hrw0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rw [hpre.r10, hrbx] at hm
    simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells, IbList]
    xsep hm
  · show 12 * ph + (a.a.nR - 0) < 13 * ph
    simp only [ph]; lia

end Region

end ConLecheX86.F2.Prove.F11.Blk.RbCut
