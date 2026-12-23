import ConLecheX86.F2.Compose.FrPost.PureTopJ5
import ConLecheX86.F2.Compose.FrPost.PartCellsHalfJ5
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.Prove.F0.LayoutFacts
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.Prove.Walk.Memo

open Kraken.X64

namespace ConLecheX86.F2.Compose.FrPost.PureTopJ5

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap initAt)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.F2.Compose.FrPost.PartCellsHalfJ5 (lZ liZ)

/-- The map's offsets that `GeomJ5` reads: six areas strictly inside the map's end, eight positive offsets,
T15's and LBV's bases 8-aligned. -/
def AreasOK (M : LMap) : Prop :=
  M.xmap + 8 * 2 ^ M.xmapMaxLog < M.endB ∧ M.xrec + 2 ^ ConLecheX86.F2.Model.Layout.XR_SHIFT * M.cXrec < M.endB ∧
  M.pair + 32 * 2 ^ M.pairMaxLog < M.endB ∧ M.rulet + 16 * 2 ^ M.sideMaxLog < M.endB ∧
  M.leqv + 16 * 2 ^ M.sideMaxLog < M.endB ∧
  M.lmemo + 32 * 2 ^ ConLecheX86.F2.Model.Layout.C_LOCAL_MAXLOG < M.endB ∧
  0 < M.xmap ∧ 0 < M.xrec ∧ 0 < M.pair ∧ 0 < M.rulet ∧ 0 < M.leqv ∧ 0 < M.lmemo ∧ 0 < M.lbv ∧
  M.lmemo % 8 = 0 ∧ M.lbv % 8 = 0

theorem areasOK_of_is {M : LMap} {L : Nat} (hM : M.Is L) : AreasOK M := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · unfold AreasOK
    decide
  · have hE : ConLecheX86.F2.Model.Layout.W_ARENA_SM ≤ (ConLecheX86.F2.Prove.F0.LayoutMap.small L).endB :=
      Nat.le_add_right _ _
    have hc :
        (ConLecheX86.F2.Prove.F0.LayoutMap.small L).xmap +
            8 * 2 ^ (ConLecheX86.F2.Prove.F0.LayoutMap.small L).xmapMaxLog < ConLecheX86.F2.Model.Layout.W_ARENA_SM ∧
          (ConLecheX86.F2.Prove.F0.LayoutMap.small L).xrec +
            2 ^ ConLecheX86.F2.Model.Layout.XR_SHIFT * (ConLecheX86.F2.Prove.F0.LayoutMap.small L).cXrec <
              ConLecheX86.F2.Model.Layout.W_ARENA_SM ∧
          (ConLecheX86.F2.Prove.F0.LayoutMap.small L).pair +
            32 * 2 ^ (ConLecheX86.F2.Prove.F0.LayoutMap.small L).pairMaxLog < ConLecheX86.F2.Model.Layout.W_ARENA_SM ∧
          (ConLecheX86.F2.Prove.F0.LayoutMap.small L).rulet +
            16 * 2 ^ (ConLecheX86.F2.Prove.F0.LayoutMap.small L).sideMaxLog < ConLecheX86.F2.Model.Layout.W_ARENA_SM ∧
          (ConLecheX86.F2.Prove.F0.LayoutMap.small L).leqv +
            16 * 2 ^ (ConLecheX86.F2.Prove.F0.LayoutMap.small L).sideMaxLog < ConLecheX86.F2.Model.Layout.W_ARENA_SM ∧
          (ConLecheX86.F2.Prove.F0.LayoutMap.small L).lmemo + 32 * 2 ^ ConLecheX86.F2.Model.Layout.C_LOCAL_MAXLOG <
            ConLecheX86.F2.Model.Layout.W_ARENA_SM ∧
          0 < (ConLecheX86.F2.Prove.F0.LayoutMap.small L).xmap ∧
          0 < (ConLecheX86.F2.Prove.F0.LayoutMap.small L).xrec ∧
          0 < (ConLecheX86.F2.Prove.F0.LayoutMap.small L).pair ∧
          0 < (ConLecheX86.F2.Prove.F0.LayoutMap.small L).rulet ∧
          0 < (ConLecheX86.F2.Prove.F0.LayoutMap.small L).leqv ∧
          0 < (ConLecheX86.F2.Prove.F0.LayoutMap.small L).lmemo ∧
          0 < (ConLecheX86.F2.Prove.F0.LayoutMap.small L).lbv ∧
          (ConLecheX86.F2.Prove.F0.LayoutMap.small L).lmemo % 8 = 0 ∧
          (ConLecheX86.F2.Prove.F0.LayoutMap.small L).lbv % 8 = 0 := by
      simp only [ConLecheX86.F2.Prove.F0.LayoutMap.small]
      decide
    unfold AreasOK
    omega

theorem logsOK_of_isF2 {M : LMap} {L : Nat} (hM : M.Is L) : M.LogsOK := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · exact ConLecheX86.F2.Prove.F0.LayoutMap.full_logsOK
  · exact ConLecheX86.F2.Prove.F0.LayoutMap.small_logsOK L

theorem lZ_ws_lengthF2 (M : LMap) (a : CallArgs) :
    (lZ M a).ws.length = 4 * 2 ^ ConLecheX86.F2.Prove.F0.LayoutJoinM.lgLocal a.b.size := by
  simp [lZ]

theorem lgLocal_leF2 (inl : Nat) :
    ConLecheX86.F2.Prove.F0.LayoutJoinM.lgLocal inl ≤ ConLecheX86.F2.Model.Layout.C_LOCAL_MAXLOG :=
  Nat.min_le_right _ _

theorem at'_geom_leF2 {M : LMap} {W : BitVec 64} (hwrap : W.toNat + M.endB ≤ 2 ^ 64) (o n : Nat)
    (ho : 0 < o) (hn : 0 < n) (h : o + n ≤ M.endB) :
    0 < (at' W o).toNat ∧ (at' W o).toNat + n ≤ 2 ^ 64 := by
  have hlt : W.toNat + o < 2 ^ 64 := by omega
  rw [ConLecheX86.Prove.F0.Layout.at'_toNat W o hlt]
  omega

theorem at'_geom_ltF2 {M : LMap} {W : BitVec 64} (hwrap : W.toNat + M.endB ≤ 2 ^ 64) (o n : Nat)
    (ho : 0 < o) (h : o + n < M.endB) : 0 < (at' W o).toNat ∧ (at' W o).toNat + n < 2 ^ 64 := by
  have hlt : W.toNat + o < 2 ^ 64 := by omega
  rw [ConLecheX86.Prove.F0.Layout.at'_toNat W o hlt]
  omega

variable [XHost]

theorem geomJ5_parts {M : LMap} {L : Nat} (hM : M.Is L) (a : CallArgs) (st : ConLecheX86.Model.Store)
    (hW : (Wof a).toNat + M.endB ≤ 2 ^ 64) (hal : (Wof a).toNat % 8 = 0) (hWr : WrOK (Wof a) L) :
    (at' (Wof a) M.walk).toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64 ∧
    (at' (Wof a) M.xmap).toNat + 8 * 2 ^ (initAt M st a.b.size).xLog < 2 ^ 64 ∧
    (at' (Wof a) M.xrec).toNat + 8 * (4 * M.cXrec) < 2 ^ 64 ∧
    (at' (Wof a) M.pair).toNat + 8 * (4 * 2 ^ (initAt M st a.b.size).pairLog) < 2 ^ 64 ∧
    (at' (Wof a) M.rulet).toNat + 8 * (2 * 2 ^ (initAt M st a.b.size).sideLog) < 2 ^ 64 ∧
    (at' (Wof a) M.leqv).toNat + 8 * (2 * 2 ^ (initAt M st a.b.size).sideLog) < 2 ^ 64 ∧
    (lZ M a).base.toNat + 8 * (lZ M a).ws.length < 2 ^ 64 ∧
    (liZ M a).base.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64 ∧
    (lZ M a).base.toNat % 8 = 0 ∧ (liZ M a).base.toNat % 8 = 0 ∧
    WrOK (lZ M a).base (8 * (lZ M a).ws.length) ∧ (liZ M a).acc (Wof a) := by
  obtain ⟨axm, axr, apa, aru, ale, alm, pxm, pxr, ppa, pru, ple, plm, plb, mlm, mlb⟩ := areasOK_of_is hM
  have hin := hM.ok.inside
  have hEL : M.endB ≤ L := hM.ok.endB_le
  have hsm := hM.small_le_endB
  have csm : ConLecheX86.F2.Model.Layout.W_SMALL_MIN = 14159970304 := rfl
  have cxr : ConLecheX86.F2.Model.Layout.XR_SHIFT = 5 := rfl
  have cml : ConLecheX86.F2.Model.Layout.C_LOCAL_MAXLOG = 21 := rfl
  have hlo := logsOK_of_isF2 hM
  have hx := ConLecheX86.F2.Prove.F0.LayoutMap.initAt_xLog_le hlo st a.b.size
  have hp := ConLecheX86.F2.Prove.F0.LayoutMap.initAt_pairLog_le hlo st a.b.size
  have hs := ConLecheX86.F2.Prove.F0.LayoutMap.initAt_sideLog_le hlo st a.b.size
  have h2x : 2 ^ (initAt M st a.b.size).xLog ≤ 2 ^ M.xmapMaxLog := Nat.pow_le_pow_right (by omega) hx
  have h2p : 2 ^ (initAt M st a.b.size).pairLog ≤ 2 ^ M.pairMaxLog := Nat.pow_le_pow_right (by omega) hp
  have h2s : 2 ^ (initAt M st a.b.size).sideLog ≤ 2 ^ M.sideMaxLog := Nat.pow_le_pow_right (by omega) hs
  have hwa : M.walk + ConLecheX86.F2.Model.Layout.C_WALK_KINDS * ConLecheX86.F2.Model.Layout.C_WALK_BYTES ≤
      M.endB :=
    hin (M.walk, ConLecheX86.F2.Model.Layout.C_WALK_KINDS * ConLecheX86.F2.Model.Layout.C_WALK_BYTES)
      (by simp [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas])
  have hlbA : M.lbv + ConLecheX86.F2.Model.Layout.C_LBV_BYTES ≤ M.endB :=
    hin (M.lbv, ConLecheX86.F2.Model.Layout.C_LBV_BYTES)
      (by simp [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas])
  have clb : ConLecheX86.F2.Model.Layout.C_LBV_BYTES = 67108864 := rfl
  have hlbw : 8 * ConLecheX86.Prove.F5.Read.lbvWords = 67108864 := by decide
  have hlg : (lZ M a).ws.length = 4 * 2 ^ ConLecheX86.F2.Prove.F0.LayoutJoinM.lgLocal a.b.size :=
    lZ_ws_lengthF2 M a
  have hlg21 : 2 ^ ConLecheX86.F2.Prove.F0.LayoutJoinM.lgLocal a.b.size ≤ 2 ^ 21 :=
    Nat.pow_le_pow_right (by omega) (by rw [← cml]; exact lgLocal_leF2 a.b.size)
  have hlZb : (lZ M a).base = at' (Wof a) M.lmemo := rfl
  have hliZb : (liZ M a).base = at' (Wof a) M.lbv := rfl
  have cbase : ConLecheX86.Prove.F5.Read.sLbvBase = 1488 := rfl
  rw [cxr] at axr
  rw [cml] at alm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ConLecheX86.Prove.F0.Layout.at'_toNat (Wof a) M.walk
      (by simp only [ConLecheX86.F2.Model.Layout.C_WALK_KINDS, ConLecheX86.F2.Model.Layout.C_WALK_BYTES] at hwa ⊢
          omega)]
    simp only [ConLecheX86.F2.Model.Layout.C_WALK_KINDS, ConLecheX86.F2.Model.Layout.C_WALK_BYTES,
      ConLecheX86.Prove.Walk.aWords, ConLecheX86.Prove.Walk.kWords] at hwa ⊢
    omega
  · exact (at'_geom_ltF2 hW M.xmap _ pxm (by omega)).2
  · exact (at'_geom_ltF2 hW M.xrec _ pxr (by omega)).2
  · exact (at'_geom_ltF2 hW M.pair _ ppa (by omega)).2
  · exact (at'_geom_ltF2 hW M.rulet _ pru (by omega)).2
  · exact (at'_geom_ltF2 hW M.leqv _ ple (by omega)).2
  · rw [hlZb, hlg]
    exact (at'_geom_ltF2 hW M.lmemo _ plm (by omega)).2
  · rw [hliZb]
    exact (at'_geom_leF2 hW M.lbv _ plb (by omega) (by omega)).2
  · rw [hlZb, ConLecheX86.Prove.F0.Layout.at'_toNat (Wof a) M.lmemo (by omega)]
    omega
  · rw [hliZb, ConLecheX86.Prove.F0.Layout.at'_toNat (Wof a) M.lbv (by omega)]
    omega
  · exact ConLecheX86.Prove.F9.ClCheck.wr_at hWr M.lmemo _ (by rw [hlg]; omega) rfl
  · unfold ConLecheX86.Prove.F5.Read.LbvImg.acc
    refine ⟨?_, ?_, ?_⟩
    · exact ConLecheX86.Prove.F9.FrPreLCells.rd_of_wr
        (ConLecheX86.Prove.F9.ClCheck.wr_at hWr ConLecheX86.Prove.F5.Read.sLbvBase 8 (by omega) rfl)
    · exact ConLecheX86.Prove.F9.FrPreLCells.rd_of_wr
        (ConLecheX86.Prove.F9.ClCheck.wr_at hWr M.lbv _ (by omega) rfl)
    · exact ConLecheX86.Prove.F9.ClCheck.wr_at hWr M.lbv _ (by omega) rfl

/-- **`GeomJ5` from the map's premise and the work region's three facts**. -/
theorem geomJ5_of {M : LMap} {L : Nat} (hM : M.Is L) (a : CallArgs) (st : ConLecheX86.Model.Store)
    (hW : (Wof a).toNat + M.endB ≤ 2 ^ 64) (hal : (Wof a).toNat % 8 = 0) (hWr : WrOK (Wof a) L) :
    GeomJ5 M a st := by
  unfold GeomJ5
  exact geomJ5_parts hM a st hW hal hWr

end ConLecheX86.F2.Compose.FrPost.PureTopJ5
