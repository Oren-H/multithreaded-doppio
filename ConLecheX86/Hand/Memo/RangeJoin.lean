import ConLecheX86.Hand.Memo.RangeCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells clearC rangeWC)

variable [XHost]

/-- **The join**: every region of the cut table met gives the final statement. -/
theorem rangeMF3_meets_num_of
    (h_entry : r_entry_stmt) (h_go : r_go_stmt) (h_low : r_low_stmt) (h_kept : r_kept_stmt) (h_ima : r_ima_stmt) (h_miss1 : r_miss1_stmt)
    (h_imrun : r_imrun_stmt) (h_mmrun : r_mmrun_stmt) (h_mmplain : r_mmplain_stmt)
    (h_kb : r_kb_stmt) (h_kba : r_kba_stmt)
    (h_kz5 : r_kz5_stmt) (h_kz6 : r_kz6_stmt) (h_kc : r_kc_stmt)
    (h_kc4 : r_kc4_stmt) (h_kc5 : r_kc5_stmt) (h_kc6 : r_kc6_stmt)
    (h_kbobs : r_kbobs_stmt) (h_kzm4 : r_kzm4_stmt) (h_kzm5 : r_kzm5_stmt) (h_kzm6 : r_kzm6_stmt)
    (h_kcobs : r_kcobs_stmt) (h_kcm4 : r_kcm4_stmt) (h_kcm5 : r_kcm5_stmt) (h_kcm6 : r_kcm6_stmt)
    (h_kl : r_kl_stmt) (h_klcmp : r_klcmp_stmt) (h_klobs : r_klobs_stmt) (h_klput : r_klput_stmt)
    (h_base : r_base_stmt) (h_run : r_run_stmt) (h_plain : r_plain_stmt) (h_gen : r_gen_stmt) (h_genm : r_genm_stmt) :
    rangeMF3_meets_num_stmt := by
  intro k kl hk hl V G en dm hcl hgn hgp hold hgm dd lows
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro y R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have hrS : RdOK t.regs.rsp.toBitVec 8 := StackOK.ret hstk hdd
    obtain ⟨x, nst, b, B⟩ := y
    obtain ⟨⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩, hnin, hng, -, -⟩, hsh⟩ := hargs
    obtain ⟨hacc, hwT⟩ := hacc
    have hF : FactsN (imT0E V G en) dm dd ⟨lows, nst, b, B⟩ x t :=
      ⟨hdf, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ⟨a10, hnin, hng, hwT, hsh⟩, a11, a12, a13, a14⟩, hacc, hstk, hrS, hal, hdd⟩
    have hmem' : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        ((rangeN (imT0E V G en) dm dd ⟨lows, nst, b, B⟩).pre x t.noMem ∗ frameN ⟨lows, nst, b, B⟩ x t R) := by
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (Entails.of_eq ?_))) hmem
      show ((rangeN (imT0E V G en) dm dd ⟨lows, nst, b, B⟩).pre x t.noMem ∗ lowCells t.regs.rsi.toBitVec lows x.vs ∗ NumCells t.regs.r14.toBitVec nst) ∗ R =
        (rangeN (imT0E V G en) dm dd ⟨lows, nst, b, B⟩).pre x t.noMem ∗ (NumCells t.regs.r14.toBitVec nst ∗ (lowCells t.regs.rsi.toBitVec lows x.vs ∗ R))
      ac_rfl
    have hto : ∀ st, (rangeN (imT0E V G en) dm dd ⟨lows, nst, b, B⟩).Outcome dd x (frameN ⟨lows, nst, b, B⟩ x t R) ra t st →
        (rangeWC (imT0E V G en) dm dd lows en).Outcome dd ⟨x, nst, b, B⟩ R ra t st := fun st h => rangeWC_same (g := ⟨lows, nst, b, B⟩) a10 h
    generalize hg : (⟨lows, nst, b, B⟩ : Gh) = g at hF hmem' hto
    generalize hR' : frameN g x t R = R' at hmem'
    have hto' : ∀ st, (rangeN (imT0E V G en) dm dd g).Outcome dd x (frameN g x t R) ra t st → (rangeWC (imT0E V G en) dm dd g.lows en).Outcome dd (g.args x) R ra t st := by
      subst hg; exact hto
    have key := (cutsN V G dm dd g x R ra t).runs_label (post := (rangeWC (imT0E V G en) dm dd g.lows en).Outcome dd (g.args x) R ra t) (fun
      | .entry => region_lift hto' (h_entry hk hl x (frameN g x t R) ra t) rfl rfl
      | .go => region_lift hto' (h_go hk x (frameN g x t R) ra t) rfl rfl
      | .low => region_lift hto' (h_low (hgp (dd - 16)) hl x (frameN g x t R) ra t) rfl rfl
      | .kept => region_lift hto' (h_kept hk x (frameN g x t R) ra t) rfl rfl
      | .ima => region_lift hto' (h_ima hk x (frameN g x t R) ra t) rfl rfl
      | .miss1 Y => region_lift hto' (h_miss1 hk x (frameN g x t R) ra t Y) rfl rfl
      | .imrun τ => h_imrun hcl hk x R ra t τ
      | .mmrun τ c => h_mmrun (hgn (dd - 32)) hk x R ra t τ c
      | .mmplain τ => region_lift hto' (h_mmplain (hgp (dd - 16)) hk x (frameN g x t R) ra t τ) rfl rfl
      | .kb => region_lift hto' (h_kb hk x (frameN g x t R) ra t) rfl rfl
      | .kba => region_lift hto' (h_kba hk x (frameN g x t R) ra t) rfl rfl
      | .kz5 Y => region_lift hto' (h_kz5 hk x (frameN g x t R) ra t Y) rfl rfl
      | .kz6 Y => region_lift hto' (h_kz6 hk x (frameN g x t R) ra t Y) rfl rfl
      | .kc Y => region_lift hto' (h_kc hk x (frameN g x t R) ra t Y) rfl rfl
      | .kc4 Y => region_lift hto' (h_kc4 hk x (frameN g x t R) ra t Y) rfl rfl
      | .kc5 Y => region_lift hto' (h_kc5 hk x (frameN g x t R) ra t Y) rfl rfl
      | .kc6 Y => region_lift hto' (h_kc6 hk x (frameN g x t R) ra t Y) rfl rfl
      | .kbobs Y => region_lift hto' (h_kbobs hk x (frameN g x t R) ra t Y) rfl rfl
      | .kzm4 Y ws => region_lift hto' (h_kzm4 hk x (frameN g x t R) ra t Y ws) rfl rfl
      | .kzm5 Y ws => region_lift hto' (h_kzm5 hk x (frameN g x t R) ra t Y ws) rfl rfl
      | .kzm6 Y ws => region_lift hto' (h_kzm6 hk x (frameN g x t R) ra t Y ws) rfl rfl
      | .kcobs Y ws => region_lift hto' (h_kcobs hk x (frameN g x t R) ra t Y ws) rfl rfl
      | .kcm4 Y ws => region_lift hto' (h_kcm4 hk x (frameN g x t R) ra t Y ws) rfl rfl
      | .kcm5 Y ws => region_lift hto' (h_kcm5 hk x (frameN g x t R) ra t Y ws) rfl rfl
      | .kcm6 Y ws => region_lift hto' (h_kcm6 hk x (frameN g x t R) ra t Y ws) rfl rfl
      | .kl => region_lift hto' (h_kl hk x (frameN g x t R) ra t) rfl rfl
      | .klcmp Y i => region_lift hto' (h_klcmp hk x (frameN g x t R) ra t Y i) rfl rfl
      | .klobs Y => region_lift hto' (h_klobs hk x (frameN g x t R) ra t Y) rfl rfl
      | .klput Y i ws => region_lift hto' (h_klput hk x (frameN g x t R) ra t Y i ws) rfl rfl
      | .base => h_base hcl hk x R ra t
      | .run c => h_run (hgn (dd - 32)) hk x R ra t c
      | .plain => region_lift hto' (h_plain (hgp (dd - 16)) hk x (frameN g x t R) ra t) rfl rfl
      | .gen => h_gen hold (hgm (dd - 32)) hk x R ra t
      | .genm τ => h_genm hold (hgm (dd - 32)) hk x R ra t τ) .entry rfl ⟨rfl, hF⟩ (by subst hR'; exact hmem')
    subst hg
    exact key
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Kept.RangeMF3
