import ConLecheX86.Compose.Bridge.FrPreIdsM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F9.ClPartsELM

open Kraken.X64

open X86WP X86WP.Heap
open ConLecheX86.Prove.F1.Apply (IdImg IdAcc)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap small areas topAreas)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK wr_at wr_from)

namespace ConLecheX86.F2.Compose.Bridge.FrPreIdsM

def idsImg0 (M : LMap) (W : BitVec 64) : IdImg :=
  ⟨⟨at' W M.nmap, List.replicate M.cIdmap 0⟩, ⟨at' W M.lmap, List.replicate M.cIdmap 0⟩,
    ⟨at' W M.emap, List.replicate M.cIdmap 0⟩, 0, 0, 0, M.cIdmap⟩

theorem idcap {M : LMap} {L : Nat} (hM : M.Is L) : 1 ≤ M.cIdmap ∧ M.cIdmap ≤ 2 ^ 32 := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · decide
  · show 1 ≤ ConLecheX86.F2.Prove.F0.LayoutMap.smIdmap L ∧ ConLecheX86.F2.Prove.F0.LayoutMap.smIdmap L ≤ 2 ^ 32
    rcases ConLecheX86.F2.Prove.F0.LayoutMap.smIdmap_cases L with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> decide

theorem idsRoom0 {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) : IdsRoom (idsImg0 M W) where
  nm := List.length_replicate
  lv := List.length_replicate
  ex := List.length_replicate
  pos := by show 1 ≤ M.cIdmap; exact (idcap hM).1
  le := by show M.cIdmap ≤ 2 ^ 32; exact (idcap hM).2

variable [XHost]

theorem idAcc0 {M : LMap} {W : BitVec 64} {L : Nat} (hw : WrOK W L) (hM : M.Is L) : IdAcc (idsImg0 M W) := by
  have hok := hM.ok
  have hle := hok.endB_le
  have hN : M.nmap + 4 * M.cIdmap ≤ M.endB := hok.inside (M.nmap, 4 * M.cIdmap)
    (by simp only [areas, topAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hL' : M.lmap + 4 * M.cIdmap ≤ M.endB := hok.inside (M.lmap, 4 * M.cIdmap)
    (by simp only [areas, topAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hE : M.emap + 4 * M.cIdmap ≤ M.endB := hok.inside (M.emap, 4 * M.cIdmap)
    (by simp only [areas, topAreas, List.mem_append, List.mem_cons, true_or, or_true])
  exact ⟨wr_at hw M.nmap (4 * M.cIdmap) (by omega) rfl, wr_at hw M.lmap (4 * M.cIdmap) (by omega) rfl,
    wr_at hw M.emap (4 * M.cIdmap) (by omega) rfl⟩

theorem idAcc_of_call (a : CallArgs) (hb : BootOK a) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a)
    (hw : WrOK a.work a.wlen) :
    IdAcc (idsImg0 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (Wof a)) :=
  idAcc0 (wr_from a.work hw (by simp only [BootOK] at hb; omega))
    (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok)

end ConLecheX86.F2.Compose.Bridge.FrPreIdsM
