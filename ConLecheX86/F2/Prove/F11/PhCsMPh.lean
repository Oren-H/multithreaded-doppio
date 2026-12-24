import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.RappC
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Prove.F11.PhCsM

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Rapp.PhCsM

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace
open ConLecheX86.F2.Prove.F11.RappsCode (code)
open ConLecheX86.Prove.F11.Rapp.PhCsM (tag_app tag_const tag_fvar fvar_fits sub1_toNat ne0_of_beq
  phAppS_const0 phAppS_notconst0 phAppS_notapp phAppS_nofv phAppS_badidx phAppS_step)

/-- A `cmpb $n` on a register or a byte that holds the low byte of the header unit `u`, taken. -/
theorem tag_eqW {m : Nat} {w : BitVec m} {u : BitVec 32} (hwu : w.toNat % 256 = u.toNat % 256) {v : NodeE}
    (ht : u.toNat % 256 = tagOf (.e v)) {n : Nat} (hn : n < 256) (hc : BitVec.setWidth 8 w = BitVec.ofNat 8 n) :
    tagOf (.e v) = n := by
  have := congrArg BitVec.toNat hc
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  lia

/-- The same test not taken. -/
theorem tag_neW {m : Nat} {w : BitVec m} {u : BitVec 32} (hwu : w.toNat % 256 = u.toNat % 256) {v : NodeE}
    (ht : u.toNat % 256 = tagOf (.e v)) {n : Nat} (hn : n < 256)
    (hc : (BitVec.setWidth 8 w == BitVec.ofNat 8 n) = false) : tagOf (.e v) ≠ n := by
  intro he
  have h0 : BitVec.setWidth 8 w = BitVec.ofNat 8 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia
  rw [h0, beq_self_eq_true] at hc
  cases hc

theorem units3 (v : NodeE) : 3 ≤ (Node.e v).units := by
  unfold Node.units; split
  · lia
  · have := words_e_ge v; lia

theorem units_big_e {v : NodeE} (hs : (Node.e v).small = false) : 6 ≤ (Node.e v).units := by
  unfold Node.units; split
  · rename_i h; rw [hs] at h; cases h
  · have := words_e_ge v; lia

theorem le_of_units {a n len : Nat} (h : a + n ≤ len) (hn : 3 ≤ n) : a + 3 ≤ len := by lia

theorem rd_u8 {P F : SepProp} {a r : BitVec 64} {us : List (BitVec 32)} {j : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hr : r = a + BitVec.ofNat 64 (4 * j)) (hj : j < us.length) :
    MemRd (Satisfies P) r .W8 ((us.getD j 0#32).setWidth 8) := by
  rw [hr]; exact ConLecheX86.Prove.Store.MemRd.of_words32_unit_lowU h (by decide) hj

theorem rd_u64 {P F : SepProp} {a r : BitVec 64} {us : List (BitVec 32)} {j : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hr : r = a + BitVec.ofNat 64 (4 * j)) (hj : j + 2 + 1 < us.length) :
    MemRd (Satisfies P) (r + BitVec.ofNat 64 8) .W64 (u64At us (j + 2)) := by
  have e : r + BitVec.ofNat 64 8 = a + BitVec.ofNat 64 (4 * (j + 2)) := by
    rw [hr, show 4 * (j + 2) = 4 * j + 8 by lia, BitVec.ofNat_add, BitVec.add_assoc]
  rw [e]; exact ConLecheX86.Prove.Store.MemRd.of_words32_pairU h hj

theorem rd_unit {P F : SepProp} {a r : BitVec 64} {us : List (BitVec 32)} {j q c : Nat}
    (h : P ⊢ (X86WP.Heap.pointsToWords32 a us) ∗ F) (hr : r = a + BitVec.ofNat 64 (4 * j)) (hc : c = 4 * q)
    (hj : j + q < us.length) (hN : 4 * us.length ≤ 2 ^ 64) :
    MemRd (Satisfies P) (r + BitVec.ofNat 64 c) .W32 (us.getD (j + q) 0#32) := by
  have hk : (r + BitVec.ofNat 64 c - a).toNat = 4 * (j + q) := by
    subst hr; subst hc
    rw [show a + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 (4 * q) - a =
      BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 (4 * q) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    lia
  have hm := X86WP.Heap.MemRd.of_words32_in h hk (by lia) (by lia)
  rwa [show 4 * (j + q) / 4 = j + q by lia] at hm

theorem rdok_unit [XHost] {a r : BitVec 64} {N j c n : Nat} (hw : RdOK a N) (hr : r = a + BitVec.ofNat 64 (4 * j))
    (hb : 4 * j + c + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK (r + BitVec.ofNat 64 c) n := by
  refine RdOK.within hw ?_
  have e : r + BitVec.ofNat 64 c - a = BitVec.ofNat 64 (4 * j + c) := by
    rw [hr, BitVec.ofNat_add]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat]
  have := Nat.mod_le (4 * j + c) (2 ^ 64)
  lia

theorem rdok_unit0 [XHost] {a r : BitVec 64} {N j n : Nat} (hw : RdOK a N) (hr : r = a + BitVec.ofNat 64 (4 * j))
    (hb : 4 * j + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK r n := by
  have := rdok_unit (c := 0) hw hr (by omega) hN
  simpa using this

theorem ix4_addr0 (a idx : BitVec 64) {j : Nat} (hj : idx.toNat = j) :
    a + idx * 4#64 = a + BitVec.ofNat 64 (4 * j) := by
  rw [X86WP.Heap.WordList.ix4_addr0, hj]

theorem wpS_rd [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

/-! ## `ib_ph_app` -/

inductive Cut | entry | loop (e j : Nat)

variable [XHost]

theorem phC_pre (x : PhA) (t : MachineData) :
    phC.pre x t = StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img := rfl

def cuts (x : PhA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_ph_app" | .loop _ _ => "ib_ph_app__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ phC.args x t ∧ phC.acc x t ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop e j => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ StoreImgOK2 x.st x.img ∧ StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧
        RdOK s.regs.rsp.toBitVec 8 ∧ s.regs.rdi.toBitVec.toNat = e ∧ s.regs.rcx.toBitVec.toNat = j ∧
        (x.st.viewE? e).isSome ∧
        phAppS 0 x.st t.regs.rdi.toBitVec.toNat t.regs.r13.toBitVec.toNat = phAppS 0 x.st e j
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (phC.pre x t.noMem ∗ R))
    | .loop _ _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (phC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 1
    | .loop _ j => fun _ => j

/-- A return of `ib_ph_app`. -/
theorem ph_ret {x : PhA} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (o : Option (Handle × Handle))
    (ho : phAppS 0 x.st t.regs.rdi.toBitVec.toNat t.regs.r13.toBitVec.toNat = some o)
    (hrax : st.regs.rax.toBitVec.toNat = phW o)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ R)) :
    phC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  simp only [phC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_left (SepProp.pure_intro ⟨o, ho, hrax⟩))

theorem ph_r_entry {k : Nat} (hk : XInfixAt code k) (x : PhA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (phC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, ⟨hok, h32, hdec⟩, hacc, hrS⟩ := hpre
  xrun hk
  xcut (.loop t.regs.rdi.toBitVec.toNat t.regs.r13.toBitVec.toNat)
  · exact ⟨hsp, hsaved, hdf, hkept, hok, hacc, hrS, by rw [hdi], by rw [hsaved.2.2.2.1],
      viewE_of_decodeE hdec, rfl⟩
  · exact hm
  · lia

set_option maxHeartbeats 4000000 in
theorem ph_r_loop {k : Nat} (hk : XInfixAt code k) (x : PhA) (R : SepProp) (ra : Int64) (t : MachineData)
    (e j : Nat) :
    (cuts x R ra t).Region (phC.Outcome 0 x R ra t) (.loop e j) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hok, hacc, hrS, hdi, hcx, hve, hinv⟩ := hpre
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hve
  have har := hok.arena
  have hwf : x.st.WF := hok.wf
  obtain ⟨-, hfld, -, hs2, he32⟩ := live_facts2 hok hv
  have htag := ConLecheX86.F2.Prove.F11.viewE_tag har hv
  have h15 := hsaved.2.2.2.2.2
  have hwB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  rw [phC_pre]
  simp only [StoreCells2, HotCellsApp2, HotCells]
  rw [← h15]
  have hu3 := units3 v
  have hs3 : e + 3 ≤ x.img.us.length := by
    have h1 : e + (Node.e v).units ≤ x.img.us.length := hs2
    lia
  have hlen : s.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hdi]; lia
  have hlen2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by rw [hdi]; lia
  have hcap : 4 * x.img.us.length ≤ 2 ^ 64 := by
    have h1 := har.len
    have h2 := hok.wf2.cap_le
    lia
  xrun hk
  ·
    have hc5 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 5#8 := by assumption
    have hj0 : (s.regs.rcx.toBitVec == 0#64) = false := by assumption
    rw [hdi] at hc5
    obtain ⟨f, a, rfl⟩ := tag_app (tag_eqW (w := x.img.us.getD e 0#32) (u := x.img.us.getD e 0) rfl htag
      (by decide) hc5)
    have hff : x.img.us.getD (e + 1) 0 = BitVec.ofNat 32 f := hfld.1
    have hfa : x.img.us.getD (e + 2) 0 = BitVec.ofNat 32 a := hfld.2
    obtain ⟨hfs, has, hf3, ha3⟩ := echild2 hwf hv (Or.inl rfl)
    obtain ⟨wa, hwa⟩ := Option.isSome_iff_exists.1 has
    obtain ⟨-, hflda, -, hs2a, ha32⟩ := live_facts2 hok hwa
    have htaga := ConLecheX86.F2.Prove.F11.viewE_tag har hwa
    have hua := units3 wa
    have hs3a := le_of_units hs2a hua
    have hf32 : @LT.lt Nat instLTNat f (2 ^ 32) := by simp only [Handle] at hf3; lia
    have hj1 : j ≠ 0 := by have := ne0_of_beq hj0; lia
    have hjs : j = (j - 1) + 1 := by lia
    have hrdx : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = a := by
      rw [hdi]; exact unit_val hfa ha32
    have ha0 : s.regs.r15.toBitVec +
        BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) * 4#64 =
        s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * a) := ix4_addr0 _ _ hrdx
    have hrd0 : RdOK (s.regs.r15.toBitVec +
        BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) * 4#64) 1 :=
      rdok_unit0 hwB ha0 (by lia) hcap
    have hrd1 : RdOK (s.regs.r15.toBitVec +
        BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) * 4#64 + BitVec.ofNat 64 8) 4 :=
      rdok_unit hwB ha0 (by lia) hcap
    refine wpS_rd (rd_u8 (by xent) ha0 (by lia)) (fun hr0 => ?_)
    refine wpS_rd (rd_unit (q := 2) (c := 8) (by xent) ha0 rfl (by lia) hcap) (fun hr1 => ?_)
    xrun hk
    ·
      have hta : BitVec.setWidth 8 (x.img.us.getD a 0#32) = 2#8 := by assumption
      have hcmp : BitVec.setWidth 64 (x.img.us.getD (a + 2) 0#32) = s.regs.rcx.toBitVec - 1#64 := by assumption
      obtain ⟨i, ty, rfl⟩ := tag_fvar (tag_eqW (w := x.img.us.getD a 0#32) (u := x.img.us.getD a 0) rfl htaga
        (by decide) hta)
      have hi32 := fvar_fits hwf hwa
      have hty : ty < a := ConLecheX86.Prove.F11.Replace.kid_lt hwf hwa (by simp [Node.kids])
      have hty32 : @LT.lt Nat instLTNat ty (2 ^ 32) := by simp only [Handle] at hty; lia
      have hwi : u64At x.img.us (a + 2) = pack i ty := hflda
      obtain ⟨hi, -⟩ := u64At_pack hwi hi32 hty32
      have hidx : i = j - 1 := by
        have := congrArg BitVec.toNat hcmp
        rw [unit_val hi hi32, sub1_toNat (by lia)] at this
        lia
      xcut (.loop f (j - 1))
      · refine ⟨hsp, hsaved, hdf, hkept, hok, hacc, hrS, ?_, ?_, hfs, ?_⟩
        · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f
          rw [hdi]; exact unit_val hff hf32
        · show (s.regs.rcx.toBitVec - 1#64).toNat = j - 1
          rw [sub1_toNat (by lia), hcx]
        · rw [hinv, hjs, phAppS_step hv hwa hidx, Nat.add_sub_cancel]
      · rw [phC_pre]
        simp only [StoreCells2, HotCellsApp2, HotCells]
        rw [← h15]
        xsep hm
      · lia
    ·
      have hta : (BitVec.setWidth 8 (x.img.us.getD a 0#32) == 2#8) = false := by assumption
      xend
      refine ph_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept none ?_ rfl ?_
      · rw [hinv, hjs, phAppS_nofv hv hwa (tag_neW (w := x.img.us.getD a 0#32) (u := x.img.us.getD a 0) rfl
          htaga (by decide) hta)]
      · show m ⊨ _
        rw [hsp, h15] at hm
        simp only [StoreCells2, HotCellsApp2, HotCells]
        xsep hm
    ·
      have hta : BitVec.setWidth 8 (x.img.us.getD a 0#32) = 2#8 := by assumption
      have hcmp : (BitVec.setWidth 64 (x.img.us.getD (a + 2) 0#32) == s.regs.rcx.toBitVec - 1#64) = false := by
        assumption
      obtain ⟨i, ty, rfl⟩ := tag_fvar (tag_eqW (w := x.img.us.getD a 0#32) (u := x.img.us.getD a 0) rfl htaga
        (by decide) hta)
      have hi32 := fvar_fits hwf hwa
      have hty : ty < a := ConLecheX86.Prove.F11.Replace.kid_lt hwf hwa (by simp [Node.kids])
      have hty32 : @LT.lt Nat instLTNat ty (2 ^ 32) := by simp only [Handle] at hty; lia
      have hwi : u64At x.img.us (a + 2) = pack i ty := hflda
      obtain ⟨hi, -⟩ := u64At_pack hwi hi32 hty32
      have hidx : i ≠ j - 1 := by
        intro he
        have : BitVec.setWidth 64 (x.img.us.getD (a + 2) 0#32) = s.regs.rcx.toBitVec - 1#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [unit_val hi hi32, sub1_toNat (by lia)]
          lia
        rw [this, beq_self_eq_true] at hcmp
        cases hcmp
      xend
      refine ph_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept none ?_ rfl ?_
      · rw [hinv, hjs, phAppS_badidx hv hwa hidx]
      · show m ⊨ _
        rw [hsp, h15] at hm
        simp only [StoreCells2, HotCellsApp2, HotCells]
        xsep hm
  ·
    have hc4 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 4#8 := by assumption
    have hj0 : s.regs.rcx.toBitVec = 0#64 := by assumption
    have hj : j = 0 := by rw [← hcx, hj0]; rfl
    rw [hdi] at hc4
    obtain ⟨c, u, rfl⟩ := tag_const (tag_eqW (w := x.img.us.getD e 0#32) (u := x.img.us.getD e 0) rfl htag
      (by decide) hc4)
    have hw1 : u64At x.img.us (e + 2) = pack c u := hfld
    have hc : c < e := ConLecheX86.Prove.F11.Replace.kid_lt hwf hv (by simp [Node.kids])
    have hu : u < e := ConLecheX86.Prove.F11.Replace.kid_lt hwf hv (by simp [Node.kids])
    have hc32 : @LT.lt Nat instLTNat c (2 ^ 32) := by simp only [Handle] at hc; lia
    have hu32 : @LT.lt Nat instLTNat u (2 ^ 32) := by simp only [Handle] at hu; lia
    have hu6 : 6 ≤ (Node.e (.const c u)).units := units_big_e rfl
    have hs6 : e + 6 ≤ x.img.us.length := by
      have h1 : e + (Node.e (.const c u)).units ≤ x.img.us.length := hs2
      lia
    have ha0 : s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * e) :=
      ix4_addr0 _ _ hdi
    have hrd1 : RdOK (s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + BitVec.ofNat 64 8) 8 :=
      rdok_unit hwB ha0 (by lia) hcap
    refine wpS_rd (rd_u64 (by xent) ha0 (by lia)) (fun hr1 => ?_)
    xrun hk
    xend
    refine ph_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (some (c, u)) ?_ ?_ ?_
    · rw [hinv, hj, phAppS_const0 hv]
    · show (u64At x.img.us (e + 2)).toNat = c + u * 2 ^ 32
      rw [hw1, pack_toNat hc32 hu32]
    · show m ⊨ _
      rw [hsp, h15] at hm
      simp only [StoreCells2, HotCellsApp2, HotCells]
      xsep hm
  ·
    have hc4 : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 4#8) = false := by assumption
    have hj0 : s.regs.rcx.toBitVec = 0#64 := by assumption
    have hj : j = 0 := by rw [← hcx, hj0]; rfl
    rw [hdi] at hc4
    xend
    refine ph_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept none ?_ rfl ?_
    · rw [hinv, hj, phAppS_notconst0 hv (tag_neW (w := x.img.us.getD e 0#32) (u := x.img.us.getD e 0) rfl htag
        (by decide) hc4)]
    · show m ⊨ _
      rw [hsp, h15] at hm
      simp only [StoreCells2, HotCellsApp2, HotCells]
      xsep hm
  ·
    have hc5 : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 5#8) = false := by assumption
    have hj0 : (s.regs.rcx.toBitVec == 0#64) = false := by assumption
    have hj1 : j ≠ 0 := by have := ne0_of_beq hj0; lia
    have hjs : j = (j - 1) + 1 := by lia
    rw [hdi] at hc5
    xend
    refine ph_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept none ?_ rfl ?_
    · rw [hinv, hjs, phAppS_notapp hv (tag_neW (w := x.img.us.getD e 0#32) (u := x.img.us.getD e 0) rfl htag
        (by decide) hc5)]
    · show m ⊨ _
      rw [hsp, h15] at hm
      simp only [StoreCells2, HotCellsApp2, HotCells]
      xsep hm

theorem ph_app_meets_code {k : Nat} (hk : XInfixAt code k) :
    phC.Meets 0 (Kraken.Labels.label! "ib_ph_app") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => ph_r_entry hk x R ra t | .loop e j => ph_r_loop hk x R ra t e j)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.F11.Rapp.PhCsM
