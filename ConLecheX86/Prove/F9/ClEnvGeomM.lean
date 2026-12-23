import ConLecheX86.Prove.F9.ClPartsEL
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.Env.View
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutFactsM

open Kraken.X64

open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Model.Layout (W_END W_OVL W_OVLREC C_OVLREC W_ENV C_ENV W_SMALL_MIN)
open ConLecheX86.Prove.Env (EnvImg COVL)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK padOf)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F9.ClCheck.ELM (mapOf mapOf_is)

theorem ConLecheX86.Prove.F0.LayoutMap.LMap.OK.env_le {M : LMap} {L : Nat} (h : M.OK L) :
    M.env + M.cEnv ≤ M.endB :=
  h.inside (M.env, M.cEnv) (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])

namespace ConLecheX86.Prove.F9.ClEnvGeomM

/-- **The layout's region does not wrap**: `W' + endB ≤ 2^64` at a call whose capped `entry_layout` returned. -/
theorem wEnd_of_call {a : CallArgs} (hb : BootOK a) (he : ConLecheX86.Prove.F9.ClCheck.ELM.ElOK a)
    (hs : SliceOk a.work a.wlen) : (Wof a).toNat + (mapOf a).endB ≤ 2 ^ 64 := by
  have hM := mapOf_is he
  have hle := hM.ok.endB_le
  unfold ConLecheX86.Prove.F9.ClCheck.ELM.ElOK Lof at he
  unfold Lof at hle
  unfold BootOK at hb
  unfold SliceOk at hs
  have hW : (Wof a).toNat = a.work.toNat + (padOf a.work).toNat := by
    show (a.work + padOf a.work).toNat = _
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold W_SMALL_MIN at he; omega)]
  rw [hW]; omega

/-- An area at `W + off` of `n` words inside `[W, W + E)` lies above 0 and does not wrap. -/
theorem area_geom {W : BitVec 64} {E off n : Nat} (hW : W.toNat + E ≤ 2 ^ 64) (h0 : 0 < off)
    (hn : off + 8 * n < E) :
    0 < (W + BitVec.ofNat 64 off).toNat ∧ (W + BitVec.ofNat 64 off).toNat + 8 * n < 2 ^ 64 := by
  have hoff : off < 2 ^ 64 := by omega
  have e : (W + BitVec.ofNat 64 off).toNat = W.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt (by omega)]
  rw [e]; omega

/-- The same with the area ending at most at `W + E` (non-strict). -/
theorem area_geom_le {W : BitVec 64} {E off n : Nat} (hW : W.toNat + E ≤ 2 ^ 64) (h0 : 0 < off)
    (h1 : off < E) (hn : off + 8 * n ≤ E) :
    0 < (W + BitVec.ofNat 64 off).toNat ∧ (W + BitVec.ofNat 64 off).toNat + 8 * n ≤ 2 ^ 64 := by
  have hoff : off < 2 ^ 64 := by omega
  have e : (W + BitVec.ofNat 64 off).toNat = W.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt (by omega)]
  rw [e]; omega

/-- **`ob_geom` from the layout** over the map. -/
theorem ob_geom_of_layout {M : LMap} {L : Nat} (hM : M.Is L) {W : BitVec 64} {e : EnvImg}
    (hW : W.toNat + M.endB ≤ 2 ^ 64) (hob : e.ob = W + BitVec.ofNat 64 W_OVL) (hlen : e.ows.length = 2 * COVL) :
    0 < e.ob.toNat ∧ e.ob.toNat + 8 * e.ows.length < 2 ^ 64 := by
  have hlo := hM.small_le_endB
  have c : W_OVL + 8 * (2 * COVL) < W_SMALL_MIN := by decide
  rw [hob, hlen]
  exact area_geom hW (by decide) (by omega)

/-- **`rb_geom` from the layout** over the map. -/
theorem rb_geom_of_layout {M : LMap} {L : Nat} (hM : M.Is L) {W : BitVec 64} {e : EnvImg}
    (hW : W.toNat + M.endB ≤ 2 ^ 64) (hrb : e.rb = W + BitVec.ofNat 64 W_OVLREC) (hlen : 8 * e.rws.length ≤ C_OVLREC) :
    0 < e.rb.toNat ∧ e.rb.toNat + 8 * e.rws.length < 2 ^ 64 := by
  have hlo := hM.small_le_endB
  have c : W_OVLREC + C_OVLREC < W_SMALL_MIN := by decide
  rw [hrb]
  exact area_geom hW (by decide) (by omega)

/-- **`eb_geom` (the `≤` form) from the layout** over the map: ENV at `W' + M.env`, at most `M.cEnv` bytes. -/
theorem eb_geom_le_of_layout {M : LMap} {L : Nat} (hM : M.Is L) {W : BitVec 64} {e : EnvImg}
    (hW : W.toNat + M.endB ≤ 2 ^ 64) (heb : e.eb = W + BitVec.ofNat 64 M.env) (hlen : 8 * e.ews.length ≤ M.cEnv) :
    0 < e.eb.toNat ∧ e.eb.toNat + 8 * e.ews.length ≤ 2 ^ 64 := by
  have he := hM.ok.env_le
  have hpos : 0 < M.env ∧ M.env < M.endB ∧ 0 < M.cEnv := by
    rcases hM with ⟨rfl, -⟩ | ⟨rfl, hL, hL'⟩
    · exact ⟨by decide, by decide, by decide⟩
    · refine ⟨by simp only [small]; decide, ?_, by simp only [small]; decide⟩
      have := (small_is (L := L) hL hL').small_le_endB
      have c : (small L).env < W_SMALL_MIN := by simp only [small]; decide
      omega
  rw [heb]
  exact area_geom_le hW hpos.1 hpos.2.1 (by omega)

end ConLecheX86.Prove.F9.ClEnvGeomM

/-! Axiom prints: bare in this commit; guarded from its build. -/
