import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.Store.MakerTailAny
import ConLecheX86.F2.Prove.Store.MkNStr2
import ConLecheX86.F2.Prove.Store.MkNNum2
import ConLecheX86.F2.Prove.Store.MkConstFix2
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.Store.GenChunkMkFull2
import ConLecheX86.F2.Prove.Store.MkNNum2Text
import ConLecheX86.F2.Prove.Store.MkNStr2Text
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.MakerTail
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Store.MakerTail

namespace ConLecheX86.F2.Prove.Store.MkNStr

variable [XHost]

set_option maxHeartbeats 2000000 in
theorem r_entry_room {k : Nat} (hk : XInfixAt code k)
    (hfix : GenFix0.genFix0RC.Meets 0 (Kraken.Labels.label! "st_gen_fix0"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts mkNStrRC "st_mk_nstr" x R ra t).Region (mkNStrRC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hg, hp⟩, hdp, hds, hdi, hsi⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩,
    hstk⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨-, hp32⟩ := kid_lt2 hok (ConLecheX86.Link.isSome_nodes_of_decodeN hdp)
  obtain ⟨-, hs32⟩ := kid_lt2 hok (ConLecheX86.Link.isSome_nodes_of_decodeS hds)
  have hdi' : s.regs.rdi.toBitVec.toNat = x.p := hdi
  have hsi' : s.regs.rsi.toBitVec.toNat = x.s := hsi
  simp only [mkNStrRC, withPost, mkNStrC, StoreCells2, HotCellsApp2, HotCells, GenCells, MachineData.noMem]
  rw [← h14, ← h15]
  xrun hk
  refine exit_runs (fun m hm => ?_)
  refine Contract.Meets.use hfix (x := x.fix) (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
  · refine call0_of_sat hal hdf ?_
    simp only [GenFix0.genFix0RC, withPost, GenFix0.genFix0C, StoreCells2, HotCellsApp2, HotCells, GenCells, MachineData.noMem]
    exact hm
  · refine ⟨hok, hg, hp, ⟨hdp, hds⟩, rfl, rfl, (by dsimp only; decide),
      hdrOK_lvl (tag := 25) false (by dsimp only; decide) (by decide) rfl rfl rfl rfl rfl,
      trivial, trivial, key_regs hdi' hsi' hp32 hs32, rfl, rfl, rfl⟩
  · exact ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩
  · exact hstk
  · intro st hst
    refine Eventually.done _ (Or.inl (GenMk.tail_any (C := mkNStrRC) (cf := GenFix0.genFix0RC) (F := emp) hsp hsaved hkept (fun _ _ h => h) (fun u => ?_)
      (fun _ => trivial) (fun _ _ h => h) (by rw [emp_sepConj]; exact hst)))
    rw [sepConj_emp]
    show GenMadeRPost2 _ _ _ _ _ _ _ ⊢ GenMadeRPost2 _ _ _ _ _ _ _
    rw [GenMadeRPost2_congr (t := s.noMem) (t' := t.noMem) h14 h15]
    exact entails_refl _

/-- **`st_mk_nstr` meets `mkNStrRC`**: its contract with T_APP's limit and count kept. -/
theorem st_mk_nstr_room {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_mk_nstr k)
    (hkf : XInfixAt ConLecheX86.Text.Version29.fn.st_gen_fix kf) :
    mkNStrRC.Meets 0 (Kraken.Labels.label! "st_mk_nstr") :=
  meets_of_region (fun x R ra t => r_entry_room (code_eq_text ▸ hk) (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_room_f2 hkf) x R ra t)

end ConLecheX86.F2.Prove.Store.MkNStr

namespace ConLecheX86.F2.Prove.Store.MkNNum

variable [XHost]

set_option maxHeartbeats 2000000 in
theorem r_entry_room {k : Nat} (hk : XInfixAt code k)
    (hfix : GenFix.genFixRC.Meets 0 (Kraken.Labels.label! "st_gen_fix"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts mkNNumRC "st_mk_nnum" x R ra t).Region (mkNNumRC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hg, hp⟩, hdu, hdi, hsi⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩,
    hstk⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hn := ConLecheX86.Link.isSome_nodes_of_decodeN hdu
  obtain ⟨-, hu32⟩ := kid_lt2 hok hn
  have hdi' : s.regs.rdi.toBitVec.toNat = x.p := hdi
  have hsi' : s.regs.rsi.toBitVec.toNat = x.k := hsi
  have hk64 : x.k < 2 ^ 64 := hsi' ▸ s.regs.rsi.toBitVec.isLt
  have hrdx : s.regs.rsi.toBitVec = BitVec.ofNat 64 x.k :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hsi', Nat.mod_eq_of_lt hk64])
  simp only [mkNNumRC, withPost, mkNNumC, StoreCells2, HotCellsApp2, HotCells, GenCells, MachineData.noMem]
  rw [← h14, ← h15]
  xrun hk
  refine exit_runs (fun m hm => ?_)
  refine Contract.Meets.use hfix (x := x.fix) (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
  · refine call0_of_sat hal hdf ?_
    simp only [GenFix.genFixRC, withPost, GenFix.genFixC, StoreCells2, HotCellsApp2, HotCells, GenCells, MachineData.noMem]
    exact hm
  · refine ⟨hok, hg, hp, hdu, rfl, decide_eq_true hk64, (by dsimp only; decide),
      hdrOK_lvl (tag := 26) false (by dsimp only; decide) (by decide) rfl rfl rfl rfl rfl,
      trivial, trivial, pack0 hdi' hu32, hrdx, rfl,
      (by show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64; decide)⟩
  · exact ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩
  · exact hstk
  · intro st hst
    refine Eventually.done _ (Or.inl (GenMk.tail_any (C := mkNNumRC) (cf := GenFix.genFixRC) (F := emp) hsp hsaved hkept (fun _ _ h => h) (fun u => ?_)
      (fun _ => trivial) (fun _ _ h => h) (by rw [emp_sepConj]; exact hst)))
    rw [sepConj_emp]
    show GenMadeRPost2 _ _ _ _ _ _ _ ⊢ GenMadeRPost2 _ _ _ _ _ _ _
    rw [GenMadeRPost2_congr (t := s.noMem) (t' := t.noMem) h14 h15]
    exact entails_refl _

/-- **`st_mk_nnum` meets `mkNNumRC`**: its contract with T_APP's limit and count kept. -/
theorem st_mk_nnum_room {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_mk_nnum k)
    (hkf : XInfixAt ConLecheX86.Text.Version29.fn.st_gen_fix kf) :
    mkNNumRC.Meets 0 (Kraken.Labels.label! "st_mk_nnum") :=
  meets_of_region (fun x R ra t => r_entry_room (code_eq_text ▸ hk) (ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_room_f2 hkf) x R ra t)

end ConLecheX86.F2.Prove.Store.MkNNum

namespace ConLecheX86.F2.Prove.Store

variable [XHost]

/-- **`st_mk_const` meets `mkConstRC`**: its contract with T_APP's limit and count kept. -/
theorem st_mk_const_room {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_mk_const k) :
    mkConstRC.Meets 0 (Kraken.Labels.label! "st_mk_const") :=
  GenMk.cs_room_code (GenMk.csCode_eq_text ▸ hk)

/-- **`st_intern_str` meets `internStrRC`**: its contract with T_APP's limit and count kept. -/
theorem st_intern_str_room {k kv : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_intern_str k)
    (hkv : XInfixAt ConLecheX86.Text.Version29.fn.st_gen_var kv) :
    internStrRC.Meets 0 (Kraken.Labels.label! "st_intern_str") :=
  GenChunkMk.st_intern_str_room_full_f2 hk hkv

end ConLecheX86.F2.Prove.Store
