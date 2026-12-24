import ConLecheX86.F2.Prove.F7.LeafGuardCuts
import ConLecheX86.F2.Prove.Walk.WkFullAsk
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.F2.Prove.Walk.WnRule
import ConLecheX86.Prove.F7.WhnfCoreLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB ConLecheX86.Prove.F7.IotaB.Leaf

open_if_ns ConLecheX86.F2.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumAcc NumCells Place IsPlace keyP numW)
open ConLecheX86.F2.Prove.F11 (KWalkCells KDoorAfter)

variable [XHost]

/-- The registers that every cut keeps. -/
theorem Com.regs {x : GuardArgs} {t s q : MachineData} (h : Com x t s) (e1 : q.regs.rsp = s.regs.rsp) (e2 : q.df = s.df) (e3 : Kept s q) (e4 : q.regs.r13 = s.regs.r13)
    (e5 : q.regs.r14 = s.regs.r14) (e6 : q.regs.r15 = s.regs.r15) (e7 : q.regs.rbx = s.regs.rbx) : Com x t q := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  exact ⟨by rw [e1]; exact a1, e2.trans a2, kept_trans a3 e3, e4.trans a4, e5.trans a5, e6.trans a6, by rw [e7]; exact a7, a8⟩

/-- The look's state behind steps that change neither the marks nor the waiting nodes. -/
theorem LkR.regs {x : GuardArgs} {t s q : MachineData} {c : NumSt} {ws : List (BitVec 64)} {F : List (BitVec 32)} {i n : Nat} (h : LkR x t c ws F i n s)
    (e1 : q.regs.rsp = s.regs.rsp) (e2 : q.df = s.df) (e3 : Kept s q) (e4 : q.regs.r13 = s.regs.r13) (e5 : q.regs.r14 = s.regs.r14) (e6 : q.regs.r15 = s.regs.r15)
    (e7 : q.regs.rbx = s.regs.rbx) (e8 : q.regs.rbp = s.regs.rbp) (e9 : q.regs.r10 = s.regs.r10) (f1 : q.regs.r11 = s.regs.r11)
    (f3 : q.regs.rsi = s.regs.rsi) (f4 : q.regs.rdx = s.regs.rdx) : LkR x t c ws F i n q := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2⟩ := h
  exact ⟨a1.regs e1 e2 e3 e4 e5 e6 e7, by rw [e8]; exact a2, a3, a4, a5, a6, by rw [e9]; exact a7, by rw [f1]; exact a8, by rw [f3]; exact a9, by rw [f4]; exact b1, b2⟩

omit [XHost] in
/-- What a node that may be marked is to the arena. -/
theorem Good.at {x : GuardArgs} {base e : Nat} (himg : StoreImgOK2 x.st x.img) (h : Good x.st base e) : e < 2 ^ 32 ∧ e + 3 ≤ x.img.us.length := by
  obtain ⟨-, h3, h32⟩ := ConLecheX86.Prove.Store.kid_facts2 himg h.1
  exact ⟨h32, h3⟩

omit [XHost] in
theorem reg_eq {r : BitVec 64} {e : Nat} (h : r.toNat = e) : r = BitVec.ofNat 64 e := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [XHost] in
theorem slot_open (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := ConLecheX86.Prove.F7.WhnfCore.memRegion_four a

theorem wpS_slotWr {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P Fr : SepProp}
    (hw : WrOK (s.regs.rsp.toBitVec + 4104#64) 4) (hP : P ⊢ memRegion (s.regs.rsp.toBitVec + 4104#64) 4 ∗ Fr)
    (h : wpS rest Q E s (Satisfies (memRegion (s.regs.rsp.toBitVec + 4104#64) 4 ∗ Fr))) :
    wpS (⸨prog| movl %eax, 4104(%rsp)⸩ ++ rest) Q E s (Satisfies P) := by
  simp only [List.cons_append, List.nil_append]
  refine wpS_conseq (M' := fun m => ∃ v : BitVec 32, m ⊨ ((s.regs.rsp.toBitVec + 4104#64) ↦₃₂ v) ∗ Fr) (fun m hm => ?_) (wpS_exists fun v => ?_)
  · obtain ⟨g, hh, hk⟩ := Satisfies.mono hP hm
    rw [slot_open, sepExists_sepConj] at hh
    obtain ⟨v, hh⟩ := hh
    exact ⟨v, g, hh, hk⟩
  xstep 1
  refine wpS_conseq (fun m hm => ?_) h
  rw [slot_open, sepExists_sepConj]
  refine Satisfies.mono (Entails.sepExists_right (BitVec.setWidth 32 s.regs.rax.toBitVec) ?_) hm
  xent

theorem wpS_slotRd {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P Fr : SepProp}
    (hr : RdOK (s.regs.rsp.toBitVec + 4104#64) 4) (hP : P ⊢ memRegion (s.regs.rsp.toBitVec + 4104#64) 4 ∗ Fr)
    (h : ∀ v : BitVec 32, wpS rest Q E { s with regs := { s.regs with rcx := ⟨v.setWidth 64⟩ } } (Satisfies (memRegion (s.regs.rsp.toBitVec + 4104#64) 4 ∗ Fr))) :
    wpS (⸨prog| movl 4104(%rsp), %ecx⸩ ++ rest) Q E s (Satisfies P) := by
  simp only [List.cons_append, List.nil_append]
  refine wpS_conseq (M' := fun m => ∃ v : BitVec 32, m ⊨ ((s.regs.rsp.toBitVec + 4104#64) ↦₃₂ v) ∗ Fr) (fun m hm => ?_) (wpS_exists fun v => ?_)
  · obtain ⟨g, hh, hk⟩ := Satisfies.mono hP hm
    rw [slot_open, sepExists_sepConj] at hh
    obtain ⟨v, hh⟩ := hh
    exact ⟨v, g, hh, hk⟩
  xstep 1
  refine wpS_conseq (fun m hm => ?_) (h v)
  rw [slot_open, sepExists_sepConj]
  refine Satisfies.mono (Entails.sepExists_right v ?_) hm
  xent

theorem r_run1 {k : Nat} (hk : XInfixAt code k) (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.run1 c ws F) := by
  xenter hk
  obtain ⟨hcom, hbp, hF, hda, hfr, hkp⟩ := hpre
  have hcom' := hcom
  obtain ⟨hsp, hdf, hkept, h13, h14, h15, hbx, hal, hlo, hSA, hargs, hacc⟩ := hcom'
  obtain ⟨himg, hfab, hbase, hnum, hlim, -, -⟩ := id hargs
  obtain ⟨hB, hS, -, -, -⟩ := id hacc
  have hw4 : WrOK (s.regs.rsp.toBitVec + 4104#64) 4 := by
    have g := (hSA.guard (slack := 4152) (by lia)).2.sub 4104 4 (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 4152 = s.regs.rsp.toBitVec from hsp.symm] at g
  dsimp only [MachineData.noMem] at hbase hS
  have hgd : Good x.st t.regs.rsi.toBitVec.toNat t.regs.rsi.toBitVec.toNat := ⟨Mdl.decodeE_isSome_of_live himg.wf hbase, Under.refl _ _⟩
  obtain ⟨h32, -⟩ := hgd.at himg
  simp only [GMem, KWalkCells, BlkCore, QArea, FrameG]
  rw [← h14] at hS ⊢
  xstep 1
  refine ConLecheX86.F2.Prove.Walk.Wn.wpS_entsKeep (c := c) (F := ?Fk) (S := s.regs.r14.toBitVec) rfl hS ?hFk ?_
  case hFk => xent
  refine wpS_slotWr (Fr := ?Fs) hw4 ?hFs ?_
  case hFs => xent
  refine ConLecheX86.F2.Prove.Walk.Wn.wpS_entsZero (c := c) (F := ?Fz) (S := s.regs.r14.toBitVec) rfl hS ?hFz ?_
  case hFz => xent
  simp only [NumCells]
  xrun hk stops ["leaf_guard__put"]
  xcut (.put (ConLecheX86.F2.Prove.Walk.Wn.setEnts c 0#32) ws F t.regs.rsi.toBitVec.toNat 0 0 0)
  · refine ⟨⟨hcom.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hbp, hF, ConLecheX86.F2.Prove.Walk.Wn.setEnts_ok hda _, (hfr.marks _ _).ents _, hkp, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide, QHas.zero _ _⟩, ⟨rfl, .inl rfl⟩, ?_, hgd⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hbx]; lia
  · simp only [GMem, KWalkCells, NumCells, BlkCore, QArea, FrameG]
    rw [← h14]
    xsep hm
  · show 1000 * (16 - 0) + left 0 + 40 < 30000
    decide

theorem r_second {k : Nat} (hk : XInfixAt code k) (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (q i n : Nat) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.second c ws F q i n) := by
  xenter hk
  obtain ⟨hL, hdi, hq⟩ := hpre
  have himg := hL.1.2.2.2.2.2.2.2.2.2.2.1.1
  have hq32 : q < 2 ^ 32 := by
    rcases hq with h | h
    · lia
    · exact (h.at himg).1
  have e8 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = q := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; lia
  xrun hk stops ["leaf_guard__put", "leaf_guard__look"]
  · rename_i hz
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [show s.regs.rdi.toBitVec = 0#64 from BitVec.eq_of_toNat_eq hdi] at hz; simp at hz
    xcut (.put c ws F q 0 i n)
    · exact ⟨hL.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨rfl, .inl rfl⟩, e8, hq.resolve_left hq0⟩
    · exact hm
    · show 1000 * (16 - i) + left 0 + 40 < 1000 * (16 - i) + left q + 1
      rw [left, ite_eq_left rfl, left, ite_eq_right hq0]; lia
  · xcut (.look c ws F i n)
    · exact ⟨hL.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl, trivial⟩
    · exact hm
    · show 1000 * (16 - i) + 5 < 1000 * (16 - i) + left q + 1
      unfold left; split <;> lia

end ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
