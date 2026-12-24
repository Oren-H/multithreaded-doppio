import ConLecheX86.Compose.Bridge.FrPreIdsM
import ConLecheX86.F2.Compose.Bridge.FrPreIdsImg
import ConLecheX86.F2.Compose.Bridge.FrPreTail
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F1.Gap.ResetG

open Kraken.X64

open X86WP X86WP.Heap
open ConLecheX86.Prove.F1.Apply (IdImg IdAcc)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap small areas topAreas)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.Hand.Prove.F0.XlimWord (XlOK)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK wr_at wr_from)

namespace ConLecheX86.F2.Compose.Bridge.FrPreIdsM

theorem idcap {M : LMap} {L : Nat} (hM : M.Is L) : 1 ≤ M.cIdmap ∧ M.cIdmap ≤ 2 ^ 32 := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · decide
  · show 1 ≤ ConLecheX86.F2.Prove.F0.LayoutMap.smIdmap L ∧ ConLecheX86.F2.Prove.F0.LayoutMap.smIdmap L ≤ 2 ^ 32
    rcases ConLecheX86.F2.Prove.F0.LayoutMap.smIdmap_cases L with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> decide

/-- The maps' whole length: every place of a map is below the ids' bound or stands for a mask. -/
theorem places0 {M : LMap} {xl : Nat} (hx : XlOK M xl) (W : BitVec 64) : (idsImg0 M W xl).cap + (idsImg0 M W xl).xl = M.cIdmap := by
  have h := hx.le.2
  show M.cIdmap - xl + xl = M.cIdmap
  omega

theorem idsRoom0 {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) {xl : Nat} (hx : XlOK M xl) : IdsRoom (idsImg0 M W xl) where
  maps := ⟨List.length_replicate.trans (places0 hx W).symm, List.length_replicate, List.length_replicate.trans (places0 hx W).symm,
    Nat.le_trans (Nat.le_of_eq (places0 hx W)) (idcap hM).2, hx.imp_right And.left⟩
  exm := List.length_replicate
  xl := Nat.le_trans hx.le.1 (by decide)
  lvm := List.length_replicate
  pos := by
    have h := (idcap hM).1
    show 1 ≤ M.cIdmap - xl
    rcases hx with rfl | ⟨rfl, hc⟩ <;> omega

/-- The id maps at the entry are what `fr_reset_ids` asks for: zeros, the counters 0. -/
theorem idsReset0 {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) {xl : Nat} (hx : XlOK M xl) : ConLecheX86.F2.Prove.F1.Gap.ResetOK (idsImg0 M W xl) false :=
  .zero_ids (idsRoom0 hM W hx) rfl rfl rfl rfl rfl rfl .empty

variable [XHost]

theorem idAcc0 {M : LMap} {W : BitVec 64} {L xl : Nat} (hw : WrOK W L) (hM : M.Is L) (hx : XlOK M xl) : IdAcc (idsImg0 M W xl) := by
  have hok := hM.ok
  have hle := hok.endB_le
  have hN : M.nmap + 4 * M.cIdmap ≤ M.endB := hok.inside (M.nmap, 4 * M.cIdmap)
    (by simp only [areas, topAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hL' : M.lmap + 4 * M.cIdmap ≤ M.endB := hok.inside (M.lmap, 4 * M.cIdmap)
    (by simp only [areas, topAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hE : M.emap + 4 * M.cIdmap ≤ M.endB := hok.inside (M.emap, 4 * M.cIdmap)
    (by simp only [areas, topAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have n := wr_at hw M.nmap (4 * M.cIdmap) (by omega) rfl
  have l := wr_at hw M.lmap (4 * M.cIdmap) (by omega) rfl
  have e := wr_at hw M.emap (4 * M.cIdmap) (by omega) rfl
  have hc : 4 * (M.cIdmap - xl) ≤ 4 * M.cIdmap := Nat.mul_le_mul_left 4 (Nat.sub_le _ _)
  have hp : (idsImg0 M W xl).cap + (idsImg0 M W xl).xl = M.cIdmap := places0 hx W
  refine ⟨fun j hj => n j (Nat.lt_of_lt_of_le hj hc), fun j hj => l j (Nat.lt_of_lt_of_le hj hc), fun j hj => e j (Nat.lt_of_lt_of_le hj hc),
    ConLecheX86.F2.Compose.Bridge.FrPreTail.xm_wr hM hx l, fun h0 => ?_⟩
  rw [hp]
  exact ⟨ConLecheX86.F2.Compose.Bridge.FrPreTail.xmB_tail hM hx h0 W, n, l, e⟩

theorem idAcc_of_call (a : CallArgs) (hb : BootOK a) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a)
    (hw : WrOK a.work a.wlen) {xl : Nat} (hx : XlOK (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) xl) :
    IdAcc (idsImg0 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (Wof a) xl) :=
  idAcc0 (wr_from a.work hw (by simp only [BootOK] at hb; omega))
    (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok) hx

end ConLecheX86.F2.Compose.Bridge.FrPreIdsM
