import ConLecheX86.Prove.F10.BiInit.Acc246
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F9.ClPartsELM

open Kraken.X64

set_option autoImplicit false
set_option maxRecDepth 100000

open X86WP
open ConLecheX86.Prove.F0.Layout (at' hot0)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F0.LayoutM (img0M)
open ConLecheX86.Prove.Store
open ConLecheX86.Compose ConLecheX86.Compose.Values.PartFrAcc
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK)

namespace ConLecheX86.F2.Prove.F10.BiInit.AccM

variable [XHost]

omit [XHost] in
theorem arena_le {M : LMap} {L : Nat} (h : M.OK L) : M.arena + 4 * M.arenaLimit ≤ M.endB := by
  have := h.inside (M.arena, 2 ^ ConLecheX86.F2.Model.Layout.EL_UNIT_SHIFT * M.arenaLimit)
    (List.mem_append_right _ (by simp only [topAreas, List.mem_cons, true_or]))
  simpa only [ConLecheX86.F2.Model.Layout.EL_UNIT_SHIFT] using this

omit [XHost] in
/-- T_APP is one of the map's regions. -/
theorem tapp_le {M : LMap} {L : Nat} (h : M.OK L) : M.tapp + 4 * 2 ^ M.tappMaxLog ≤ M.endB :=
  h.inside (M.tapp, 4 * 2 ^ M.tappMaxLog)
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])

omit [XHost] in
/-- T_LAM is one of the map's regions. -/
theorem tlam_le {M : LMap} {L : Nat} (h : M.OK L) : M.tlam + 4 * 2 ^ M.tlamMaxLog ≤ M.endB :=
  h.inside (M.tlam, 4 * 2 ^ M.tlamMaxLog)
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])

omit [XHost] in
/-- T_PI is one of the map's regions. -/
theorem tpi_le {M : LMap} {L : Nat} (h : M.OK L) : M.tpi + 4 * 2 ^ M.tpiMaxLog ≤ M.endB :=
  h.inside (M.tpi, 4 * 2 ^ M.tpiMaxLog)
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])

theorem storeAcc_img0 {a : CallArgs} (hb : BootOK a) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a)
    (hw : WrOK a.work a.wlen) (inl : Nat) :
    StoreAcc2 (at' (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).arena) (Wof a)
      (img0M (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (Wof a) inl) := by
  have hM := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok).ok
  have hL : (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).endB ≤ Lof a := hM.endB_le
  have hmin : ConLecheX86.F2.Model.Layout.W_SMALL_MIN ≤ Lof a := hok
  have hw4096 : WrOK (Wof a) 4096 := by
    have h := work_wr (a := a) hb hw (off := 0) (n := 4096)
      (by simp only [ConLecheX86.F2.Model.Layout.W_SMALL_MIN] at hmin; omega)
    simpa using h
  have har : WrOK (at' (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).arena) (4 * (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).arenaLimit) :=
    work_wr hb hw (Nat.le_trans (arena_le hM) hL)
  refine ⟨hw4096, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hlen : (img0M (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (Wof a) inl).us.length =
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).arenaLimit := by
      simp only [img0M, List.length_replicate]
    rw [hlen]
    exact RdOK.of_wr har
  ·
    have hlg : lgAppM (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap inl ≤
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tappMaxLog :=
      ConLecheX86.Prove.F10.BiInit.PartAcc.log_le_max _ _ _
    have h2 : (2 : Nat) ^ lgAppM (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap inl ≤
        2 ^ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tappMaxLog :=
      Nat.pow_le_pow_right (by omega) hlg
    simp only [img0M, ConLecheX86.F2.Prove.F0.TappLimit.tapp0, HotImg.n]
    have hr := Nat.le_trans (tapp_le hM) hL
    exact work_wr hb hw (by omega)
  ·
    have hlg : lgLamM (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap inl ≤
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tlamMaxLog :=
      ConLecheX86.Prove.F10.BiInit.PartAcc.log_le_max _ _ _
    have h2 : (2 : Nat) ^ lgLamM (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap inl ≤
        2 ^ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tlamMaxLog :=
      Nat.pow_le_pow_right (by omega) hlg
    simp only [img0M, hot0, HotImg.n]
    have hr := Nat.le_trans (tlam_le hM) hL
    exact work_wr hb hw (by omega)
  ·
    have hlg : lgPiM (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap inl ≤
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tpiMaxLog :=
      ConLecheX86.Prove.F10.BiInit.PartAcc.log_le_max _ _ _
    have h2 : (2 : Nat) ^ lgPiM (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap inl ≤
        2 ^ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tpiMaxLog :=
      Nat.pow_le_pow_right (by omega) hlg
    simp only [img0M, hot0, HotImg.n]
    have hr := Nat.le_trans (tpi_le hM) hL
    exact work_wr hb hw (by omega)
  ·
    show WrOK (at' (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).arena + 0#64)
      (4 * ((List.replicate (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).arenaLimit (0 : BitVec 32)).length - 0))
    rw [BitVec.add_zero, List.length_replicate]; exact har
  ·
    intro h v hn
    simp [img0M, ConLecheX86.Model.Store.empty2, ConLecheX86.Model.Store.node?] at hn

theorem hArea_wr {a : CallArgs} (hb : BootOK a) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a)
    (hw : WrOK a.work a.wlen) : WrOK (Wof a + 8192#64) 16384 := by
  have hmin : ConLecheX86.F2.Model.Layout.W_SMALL_MIN ≤ Lof a := hok
  exact work_wr hb hw (off := 8192) (n := 16384)
    (by simp only [ConLecheX86.F2.Model.Layout.W_SMALL_MIN] at hmin; omega)

end ConLecheX86.F2.Prove.F10.BiInit.AccM
