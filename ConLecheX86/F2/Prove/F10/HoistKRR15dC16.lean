import ConLecheX86.Prove.F10.HoistPXC16
import ConLecheX86.F2.Prove.F10.HoistKEndC16
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Prove.F10.HoistCutsC16
import ConLecheX86.F2.Prove.F10.HoistPFC16
import ConLecheX86.F2.Prove.F10.HoistPUC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC hoistCK hiKeep16)

/-! ## Address and list arithmetic -/

private theorem off_x15dK (a : BitVec 64) (o : Nat) (ho : o < 2 ^ 64) : (a + BitVec.ofNat 64 o - a).toNat = o := by
  have e : a + BitVec.ofNat 64 o - a = BitVec.ofNat 64 o := by
    generalize BitVec.ofNat 64 o = D
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]

private theorem addr8_x15dK (a r : BitVec 64) (c : Nat) (h : 8 * r.toNat + c < 2 ^ 64) :
    (a + r * 8#64 + BitVec.ofNat 64 c - a).toNat = 8 * r.toNat + c := by
  have e : a + r * 8#64 + BitVec.ofNat 64 c - a = r * 8#64 + BitVec.ofNat 64 c := by
    generalize r * 8#64 = D
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

private theorem addr8b_x15dK (r : BitVec 64) (c : Nat) (h : 8 * r.toNat + c < 2 ^ 64) :
    (r * 8#64 + BitVec.ofNat 64 c).toNat = 8 * r.toNat + c := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

private theorem gs_x15dK (l : List (BitVec 64)) (i j : Nat) (v d : BitVec 64) :
    (l.set i v).getD j d = if i = j ∧ j < l.length then v else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · simp [hl]
    · simp [hl]
  · simp [h]

/-- The measure falls from the FP loop into H1, in the form the normaliser leaves (`2 ^ 100` evaluated, the
`- 0` of `rbx = 0` dropped); the powers above 2^256 kept as atoms: `2^700 = 2^600 2^100`, `2^600 = 2^500 2^100`. -/
private theorem meas_x15dK (M c : Nat) (h : M ≤ 2 ^ 28) :
    2 ^ 600 + (M + 1) * 1267650600228229401496703205376 < 2 ^ 700 + c := by
  have e : (2 : Nat) ^ 700 = 2 ^ 600 * 2 ^ 100 := by rw [← Nat.pow_add]
  have e2 : (2 : Nat) ^ 600 = 2 ^ 500 * 2 ^ 100 := by rw [← Nat.pow_add]
  have hq : (2 : Nat) ^ 100 = 1267650600228229401496703205376 := by decide
  have h2 : 2 ^ 600 * 2 ≤ 2 ^ 600 * 2 ^ 100 := Nat.mul_le_mul_left _ (by decide)
  have h3 : 2 ^ 29 * 2 ^ 100 ≤ 2 ^ 500 * 2 ^ 100 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))
  rw [← e2] at h3
  rw [e]
  rw [hq] at h2 h3 ⊢
  lia

private theorem gsne_x15dK (l : List (BitVec 64)) {i j : Nat} (v d : BitVec 64) (h : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  rw [gs_x15dK]; simp [h]

variable [XHost]

/-- A store into FP (words 33 .. 47) keeps the carve's fixed words. -/
private theorem fixC_set_x15dK {x : HArgs hoistV} {g : Geo} {fw : List (BitVec 64)} (h : FixC x g fw) {i : Nat}
    (v : BitVec 64) (h1 : 33 ≤ i) (h2 : i < 48) : FixC x g (fw.set i v) := by
  obtain ⟨⟨hl, e0, e1, e2, e3, e4, e32⟩, ⟨e6, e7, e9⟩, e5, e10, e11, e12, e13, e14, e15, e16, e78⟩ := h
  refine ⟨⟨by rw [List.length_set]; exact hl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  all_goals (simp (disch := lia) only [gsne_x15dK]; assumption)

/-- A store into FP keeps H1's zero facts. -/
private theorem z1_set_x15dK {x : HArgs hoistV} {g : Geo} {fw : List (BitVec 64)} (h : Z1 x g (im0 x g fw))
    {i : Nat} (v : BitVec 64) (h1 : 33 ≤ i) : Z1 x g (im0 x g (fw.set i v)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  simp only [im0] at a1 a2 a3 a4 a5 a6 a7 a8
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (simp (disch := lia) only [im0, gsne_x15dK]; assumption)

/-- IX at the start of H1: empty. -/
private theorem ixAt0_x15dK (x : HArgs hoistV) (g : Geo) (fw : List (BitVec 64)) (h8 : fw.getD 8 0 = 0) :
    IXAt x g (im0 x g fw) 0 [] := by
  have e : ixF (xsOf x) 0 [] = fun _ => none := funext (ixF_zero (xsOf x))
  refine ⟨0, h8, Nat.zero_le _, ?_, ?_⟩
  · rw [e]; exact ix_empty g.lg
  · rw [e]; exact IXNoZero.empty

/-- FP at the start of H1: every word none (0). -/
private theorem fpAt0_x15dK (x : HArgs hoistV) (fw : List (BitVec 64)) (h : ∀ j < 15, fw.getD (33 + j) 0 = 0) :
    FPAt x fw 0 [] := by
  have e' : ixF (xsOf x) 0 [] = fun _ => none := funext (ixF_zero (xsOf x))
  intro j hj
  have e : fpF x.st (xsOf x) 0 [] j = none := by
    unfold fpF; rw [e']; cases findN? x.st (opName j) <;> rfl
  rw [e, h j hj]; rfl

/-- OPS at the start of H1: empty. -/
private theorem opsAt0_x15dK (x : HArgs hoistV) (fw : List (BitVec 64)) (h : fw.getD 18 0 = 0) : OpsAt x fw 0 := by
  unfold OpsAt
  rw [opsF_zero]
  exact ⟨by simp, h, fun j hj => absurd hj (by simp)⟩

set_option maxHeartbeats 4000000 in
theorem r_fp0K {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (fw : List (BitVec 64)) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.fp0 g fw) := by
  xenter hk
  obtain ⟨hbase, hf8, hz1, hf18, hcx, hcl⟩ := hpre
  have hbase' := hbase
  obtain ⟨hcom, hfix, hgeo, hlc⟩ := hbase'
  have hcom' := hcom
  obtain ⟨hsp, h14, h15, hdf, hkept, hrd, hwr, hargs, hacc, hm6, hmn, hn28, ht30⟩ := hcom'
  have hlen : fw.length = 79 := hfix.1.1
  have hf5 : fw.getD 5 0 = (hiOf x).hb := hfix.2.2.1
  have f40 : (s.regs.rsp.toBitVec + 40#64 - s.regs.rsp.toBitVec).toNat = 40 := off_x15dK _ 40 (by lia)
  have i264 : (s.regs.rsp.toBitVec + s.regs.rcx.toBitVec * 8#64 + 264#64 - s.regs.rsp.toBitVec).toNat =
      8 * s.regs.rcx.toBitVec.toNat + 264 := addr8_x15dK _ _ 264 (by lia)
  have i264b : (s.regs.rcx.toBitVec * 8#64 + 264#64).toNat = 8 * s.regs.rcx.toBitVec.toNat + 264 :=
    addr8b_x15dK _ 264 (by lia)
  simp only [fr, bodyC, areaC, im0, StoreCells2, DeclCells, OrderCells]
  xrun hk
  ·
    rename_i hne
    have hj : s.regs.rcx.toBitVec.toNat < 15 := by
      rcases Nat.lt_or_ge s.regs.rcx.toBitVec.toNat 15 with h | h
      · exact h
      · exfalso
        have e : BitVec.setWidth 32 s.regs.rcx.toBitVec = 15#32 := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
        rw [e] at hne; exact absurd hne (by decide)
    have hrc' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec + 1#32)).toNat =
        s.regs.rcx.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    simp only [i264b, show (8 * s.regs.rcx.toBitVec.toNat + 264) / 8 = 33 + s.regs.rcx.toBitVec.toNat by lia]
    xcut (.fp0 g (fw.set (33 + s.regs.rcx.toBitVec.toNat) 0#64))
    · refine ⟨⟨hcom, fixC_set_x15dK (fw := fw) hfix 0#64 (by lia) (by lia), hgeo, hlc⟩, ?_,
        z1_set_x15dK hz1 0#64 (by lia), ?_, ?_, ?_⟩
      · simp (disch := lia) only [gsne_x15dK]; exact hf8
      · simp (disch := lia) only [gsne_x15dK]; exact hf18
      · lia
      · rw [hrc']
        intro j' hj'
        rw [gs_x15dK]
        split
        · rfl
        · rename_i hn
          have : j' < s.regs.rcx.toBitVec.toNat := by
            rcases Nat.lt_or_ge j' s.regs.rcx.toBitVec.toNat with h | h
            · exact h
            · exact absurd ⟨by lia, by lia⟩ hn
          exact hcl j' this
    · simp only [fr, bodyC, areaC, im0, StoreCells2, DeclCells, OrderCells]
      xsep hm
    · lia
  ·
    rename_i heq _
    have h15' : s.regs.rcx.toBitVec.toNat = 15 := by
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; lia
    xcut (.h1Rec g (im0 x g fw))
    · refine ⟨hbase, hz1, by simp, hf5, ?_, ?_, ?_⟩
      · exact ixAt0_x15dK x g fw hf8
      · exact fpAt0_x15dK x fw (fun j hj => hcl j (by lia))
      · exact opsAt0_x15dK x fw hf18
    · simp only [fr, bodyC, areaC, im0, StoreCells2, DeclCells, OrderCells]
      xsep hm
    · exact meas_x15dK _ _ (by lia)

end ConLecheX86.F2.Prove.F10.HoistC16
