import ConLecheX86.F2.Prove.F7.LeafMarkCall

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F11 (KWalkCells)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt)

variable [XHost]

omit [XHost] in
/-- The annotation's place and the node's end. -/
theorem fvar_word {x : GoArgs} {i ty : Nat} (himg : StoreImgOK2 x.st x.img) (he32 : x.e < 2 ^ 32) (h : FvarFacts x i ty) :
    x.img.us.getD (x.e + 3) 0 = BitVec.ofNat 32 ty ∧ x.e + 6 ≤ x.img.us.length := by
  obtain ⟨hv, hty, -, hfld, hi⟩ := h
  try simp only [Handle] at hty
  refine ⟨(ConLecheX86.Prove.Store.u64At_pack hfld hi (Nat.lt_trans hty he32)).2, ?_⟩
  have h1 := (F2.Prove.F11.viewE_span himg.wf2 himg.arena hv).2
  rw [ConLecheX86.Prove.Store.units_big rfl] at h1
  have h3 := ConLecheX86.Prove.F11.words_e_ge (.fvar i ty)
  simp only [Handle] at h1 h3 ⊢
  lia

theorem r_fvar {k : Nat} (hk : XInfixAt code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i ty : Nat) (c2 : NumSt) :
    (cuts3 N x R ra t).Region (MarkFin N x R ra t) (.fvar i ty c2) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, h8, hpst, hfv⟩ := hpre
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, hpre0, hlo, hmT, hr8, hc0⟩ := id hargs
  obtain ⟨himg, hdec, hbok, -⟩ := id hpre0
  xrun hk stops ["leaf_mark__scan"]
  xcut (Cut3.scan i ty 0 c2)
  · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, h8, hpst, hfv, trivial, hc0, fun k h => absurd h (Nat.not_lt_zero _)⟩
  · exact hm

theorem r_scan {k : Nat} (hk : XInfixAt code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i ty j : Nat) (c2 : NumSt) :
    (cuts3 N x R ra t).Region (MarkFin N x R ra t) (.scan i ty j c2) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, h8, hpst, hfv, hrcx, hjc, hinv⟩ := hpre
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, hpre0, hlo, hmT, hr8, hc0⟩ := id hargs
  obtain ⟨himg, hdec, hbok, -⟩ := id hpre0
  obtain ⟨hB, hS, hN, hWs, hSA⟩ := id hacc
  dsimp only [leafMarkC, MachineData.noMem] at hWs
  obtain ⟨he32, -⟩ := e_bounds himg hdec
  obtain ⟨hw3, hix6⟩ := fvar_word himg he32 hfv
  have hfvv := hfv
  obtain ⟨hv, hty, hdt, -, -⟩ := hfvv
  have hLf : Lf x.st x.e = [x.e] ++ Lf x.st ty := Lf_fvar_eq hfvT hv hty
  have hbok1 : BlkOK true x.b := hmT ▸ hbok
  obtain ⟨hlen, hc1, -⟩ := id hbok1
  simp only [ArmMem, GoMem, KWalkCells, hmT, BlkCore]
  rw [← hbp] at hWs ⊢
  have hbx32 : BitVec.setWidth 32 s.regs.rbx.toBitVec = BitVec.ofNat 32 x.e := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hbx]
  have hj4 : (s.regs.rcx.toBitVec * 4#64).toNat = 4 * j := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
  have hj' : BitVec.toNat (s.regs.rcx.toBitVec * 4#64) / 4 = j := by rw [hj4]; lia
  have hr1 : (s.regs.r8.toBitVec - 1#64).toNat = x.b.c - 1 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hl4 : ((s.regs.r8.toBitVec - 1#64) * 4#64).toNat = 4 * (x.b.c - 1) := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hr1]; lia
  have hl' : BitVec.toNat ((s.regs.r8.toBitVec - 1#64) * 4#64) / 4 = x.b.c - 1 := by rw [hl4]; lia
  have hregs : ∀ q : MachineData, q.regs.rsp = s.regs.rsp → q.regs.rbx = s.regs.rbx → q.regs.rbp = s.regs.rbp → q.regs.r12 = s.regs.r12 → q.regs.r13 = s.regs.r13 →
      q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.df = s.df → Kept s q → ArmRegs x t q :=
    fun q a1 a2 a3 a4 a5 a6 a7 b1 b2 => ⟨by rw [a1]; exact hsp, by rw [a2]; exact hbx, a3.trans hbp, a4.trans h12, a5.trans h13, a6.trans h14, a7.trans h15,
      b1.trans hdf, kept_trans hkept b2⟩
  xrun hk stops ["leaf_mark__scan", "leaf_mark__type", "leaf_mark__out"]
  ·
    rename_i hne hend
    rw [hj', hbx32] at hne
    have hF : (x.b.F.getD j 0#32).toNat ≠ x.e := fun h => by
      rw [show x.b.F.getD j 0#32 = BitVec.ofNat 32 x.e by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hne
      simp at hne
    have hrc1 : (s.regs.rcx.toBitVec + 1#64).toNat = j + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hne' : j + 1 ≠ x.b.c := fun e => absurd (BitVec.eq_of_toNat_eq (by rw [hrc1, h8, e])) (beq_eq_false_iff_ne.mp hend)
    xcut (Cut3.scan i ty (j + 1) c2)
    · exact ⟨hregs _ rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hstatic, h8, hpst, hfv, hrc1, by lia, fun k hk => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
        · exact hinv k h
        · subst h; exact hF⟩
    · simp only [ArmMem, GoMem, KWalkCells, hmT, BlkCore]
      rw [← hbp]
      xsep hm
    · lia
  ·
    rename_i hne hend
    rw [hj', hbx32] at hne
    have hF : (x.b.F.getD j 0#32).toNat ≠ x.e := fun h => by
      rw [show x.b.F.getD j 0#32 = BitVec.ofNat 32 x.e by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hne
      simp at hne
    have hj1 : j + 1 = x.b.c := by
      rw [← h8, ← hend]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hdn : Done x.A x.m x.b [x.e] := by
      rw [hmT]
      exact step1_none hbok1 fun k hk => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show k < j + 1 by lia) with h | h
        · exact hinv k h
        · subst h; exact hF
    xcut (Cut3.type ty [x.e] x.b c2)
    · exact ⟨hregs _ rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hstatic, h8, hpst, hc0, hty, hdt, hw3, hix6, hLf, hbok,
        ConLecheX86.Prove.F7.IotaB.Leaf.Grows.refl _ _ _, hdn⟩
    · simp only [ArmMem, GoMem, KWalkCells, hmT, BlkCore]
      rw [← hbp]
      xsep hm
    · lia
  ·
    rename_i heq h1
    rw [hj', hbx32] at heq
    have hF : (x.b.F.getD j 0#32).toNat = x.e := by rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he32]
    have hc : x.b.c = 1 := by rw [← h8, h1]; rfl
    obtain ⟨g1, g2, -⟩ := step1_last (A := x.A) hbok1 hjc hF hc
    xcut (Cut3.out ⟨x.b.F, 0⟩ c2)
    · exact ⟨hregs _ rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hstatic, by show (s.regs.r8.toBitVec - 1#64).toNat = 0; rw [hr1, hc],
        post_all (b' := ⟨x.b.F, 0⟩) (hpst.grow (by rw [hmT]; exact g2)) hmT rfl (by rw [hmT]; exact g1) (by rw [hmT]; exact g2) (fun l h => by rw [hLf]; exact List.mem_append_left _ h)⟩
    · simp only [ArmMem, GoMem, KWalkCells, hmT, BlkCore]
      rw [← hbp]
      xsep hm
    · lia
  ·
    rename_i heq h1
    rw [hj', hbx32] at heq
    have hF : (x.b.F.getD j 0#32).toNat = x.e := by rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he32]
    have hc : x.b.c ≠ 1 := fun h => by
      rw [show s.regs.r8.toBitVec = 1#64 from BitVec.eq_of_toNat_eq (by rw [h8, h]; rfl)] at h1; simp at h1
    obtain ⟨g1, g2, g3⟩ := step1_hit (A := x.A) hbok1 hjc hF
    xcut (Cut3.type ty [x.e] (x.b.drop j) c2)
    · exact ⟨hregs _ rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hstatic, hr1, hpst.grow (by rw [hmT]; exact g2), by show 0 < x.b.c - 1; lia, hty, hdt, hw3, hix6, hLf,
        by rw [hmT]; exact g1, by rw [hmT]; exact g2, by rw [hmT]; exact g3⟩
    · simp only [ArmMem, GoMem, KWalkCells, hmT, BlkCore, Blk.drop]
      rw [← hbp]
      simp only [hj', hl'] at hm
      xsep hm
    · lia

end ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof
