import ConLecheX86.Hand.Memo.RangeCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo

variable [XHost]

/-- **The join**: every region of the cut table met gives the final statement. -/
theorem rangeMF3_meets_tab_of
    (h_entry : r_entry_stmt) (h_go : r_go_stmt) (h_ima : r_ima_stmt) (h_miss1 : r_miss1_stmt)
    (h_imrun : r_imrun_stmt) (h_mmrun : r_mmrun_stmt) (h_mmplain : r_mmplain_stmt)
    (h_kb : r_kb_stmt) (h_kba : r_kba_stmt)
    (h_kz5 : r_kz5_stmt) (h_kz6 : r_kz6_stmt) (h_kc : r_kc_stmt)
    (h_kc4 : r_kc4_stmt) (h_kc5 : r_kc5_stmt) (h_kc6 : r_kc6_stmt)
    (h_kbobs : r_kbobs_stmt) (h_kzm4 : r_kzm4_stmt) (h_kzm5 : r_kzm5_stmt) (h_kzm6 : r_kzm6_stmt)
    (h_kcobs : r_kcobs_stmt) (h_kcm4 : r_kcm4_stmt) (h_kcm5 : r_kcm5_stmt) (h_kcm6 : r_kcm6_stmt)
    (h_kl : r_kl_stmt) (h_klcmp : r_klcmp_stmt) (h_klobs : r_klobs_stmt) (h_klput : r_klput_stmt)
    (h_base : r_base_stmt) (h_key : r_key_stmt) (h_run : r_run_stmt) (h_plain : r_plain_stmt) :
    rangeMF3_meets_tab_stmt := by
  intro k hk V G dm cal hgo dd lows
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have hrS : RdOK t.regs.rsp.toBitVec 8 := StackOK.ret hstk hdd
    generalize hR' : (lowCells t.regs.rsi.toBitVec lows x.vs ∗ R) = R'
    have hmem' : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((rangeT (imT V G) dm dd lows).pre x t.noMem ∗ R') := by
      rw [← hR', ← sepConj_assoc ((rangeT (imT V G) dm dd lows).pre x t.noMem)]; exact hmem
    have hto : ∀ st, (rangeT (imT V G) dm dd lows).Outcome dd x R' ra t st → (rangeTC (imT V G) dm dd lows).Outcome dd x R ra t st := fun st h => rangeTC_outcome (hR' ▸ h)
    exact (cutsF V G dm dd lows x R' ra t).runs_label (fun
      | .entry => region_mono hto (h_entry hk x R' ra t)
      | .go => region_mono hto (h_go hk x R' ra t)
      | .ima => region_mono hto (h_ima hk x R' ra t)
      | .miss1 Y => region_mono hto (h_miss1 hk x R' ra t Y)
      | .imrun τ => region_mono hto (h_imrun cal hk x R' ra t τ)
      | .mmrun τ g ws => hR' ▸ h_mmrun (hgo (dd - 32)).1 hk x R ra t τ g ws
      | .mmplain τ => region_mono hto (h_mmplain (hgo (dd - 16)).2 hk x R' ra t τ)
      | .kb => region_mono hto (h_kb hk x R' ra t)
      | .kba => region_mono hto (h_kba hk x R' ra t)
      | .kz5 Y => region_mono hto (h_kz5 hk x R' ra t Y)
      | .kz6 Y => region_mono hto (h_kz6 hk x R' ra t Y)
      | .kc Y => region_mono hto (h_kc hk x R' ra t Y)
      | .kc4 Y => region_mono hto (h_kc4 hk x R' ra t Y)
      | .kc5 Y => region_mono hto (h_kc5 hk x R' ra t Y)
      | .kc6 Y => region_mono hto (h_kc6 hk x R' ra t Y)
      | .kbobs Y => region_mono hto (h_kbobs hk x R' ra t Y)
      | .kzm4 Y ws => region_mono hto (h_kzm4 hk x R' ra t Y ws)
      | .kzm5 Y ws => region_mono hto (h_kzm5 hk x R' ra t Y ws)
      | .kzm6 Y ws => region_mono hto (h_kzm6 hk x R' ra t Y ws)
      | .kcobs Y ws => region_mono hto (h_kcobs hk x R' ra t Y ws)
      | .kcm4 Y ws => region_mono hto (h_kcm4 hk x R' ra t Y ws)
      | .kcm5 Y ws => region_mono hto (h_kcm5 hk x R' ra t Y ws)
      | .kcm6 Y ws => region_mono hto (h_kcm6 hk x R' ra t Y ws)
      | .kl => region_mono hto (h_kl hk x R' ra t)
      | .klcmp Y i => region_mono hto (h_klcmp hk x R' ra t Y i)
      | .klobs Y => region_mono hto (h_klobs hk x R' ra t Y)
      | .klput Y i ws => region_mono hto (h_klput hk x R' ra t Y i ws)
      | .base => region_mono hto (h_base hk x R' ra t)
      | .key => region_mono hto (h_key cal hk x R' ra t)
      | .run g ws => hR' ▸ h_run (hgo (dd - 32)).1 hk x R ra t g ws
      | .plain => region_mono hto (h_plain (hgo (dd - 16)).2 hk x R' ra t)) .entry rfl
      ⟨rfl, hdf, hargs, hacc, hstk, hrS, hal, hdd⟩ hmem'
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Kept.RangeMF3
