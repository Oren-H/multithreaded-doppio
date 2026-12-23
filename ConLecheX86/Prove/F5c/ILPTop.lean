import ConLecheX86.Prove.F5c.ILPGoFacts
import ConLecheX86.Prove.Walk.Wrap

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell)

namespace ConLecheX86.Prove.F5c.ILPTop

open ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.ILPGo

variable [XHost]

/-- The three words pushed at the entry: the caller's `rbx rbp r12`. -/
def Pushed3 (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec)

theorem ilpC_pre (V : Tables) (x : LPArgs V) (t : MachineData) :
    (ilpC V).pre x t.noMem = LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi
      x.gen x.ws := rfl

theorem lpMem_eq {V : Tables} (x : LPArgs V) (B S r : BitVec 64) (img : StoreImg) (vi : V.Img) (g : BitVec 32)
    (ws : List (BitVec 64)) :
    LPMem x B S r img vi g ws = (StoreCells B S img ∗ V.cells S vi ∗ x.L.cells ∗ LimitCell S x.lim ∗
      WalkCells S g x.wbase ws ∗ StackCells x.lo r) := rfl

theorem walkCells_eq (S : BitVec 64) (g : BitVec 32) (wbase : BitVec 64) (ws : List (BitVec 64)) :
    WalkCells S g wbase ws = (((S + 532#64) ↦₃₂ g) ∗ ((S + 928#64) ↦₆₄ wbase) ∗ (wbase ↦₆₄* ws)) := rfl

theorem pushed3_eq (t : MachineData) : Pushed3 t =
    (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec)) := rfl

/-! ## The header's `hasLP` bit (`testl $512`) -/

omit [XHost] in
theorem bit9 (w : BitVec 64) : ((BitVec.setWidth 32 w &&& 512#32) == 0#32) = !(decide (fld w 9 1 = 1)) := by
  have e : (512#32 : BitVec 32) = BitVec.twoPow 32 9 := by decide
  rw [e, BitVec.and_twoPow, BitVec.getLsbD_setWidth]
  have hb : w.getLsbD 9 = decide (fld w 9 1 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
    simp only [Nat.one_and_eq_mod_two, fld, Nat.pow_one]
    rcases Nat.mod_two_eq_zero_or_one (w.toNat / 2 ^ 9) with h | h <;> simp [h]
  rw [hb]
  rcases (decide (fld w 9 1 = 1))
  · simp
  · simp only [Bool.not_true]; decide

omit [XHost] in
theorem zext32 {r : BitVec 64} (h : r.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
  simp only [BitVec.toNat_setWidth]; omega

/-! ## The stack below the entry -/

omit [XHost] in
theorem stack4 {lo r : BitVec 64} (h : lo.toNat + 32 ≤ r.toNat) :
    StackCells lo r = StackCells lo (r - 32#64) ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
      (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8))) := by
  have hr := r.isLt
  have e32 : (r - 32#64).toNat = r.toNat - 32 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  show memRegion lo (r.toNat - lo.toNat) = memRegion lo ((r - 32#64).toNat - lo.toNat) ∗ _
  rw [e32]
  have e1 := memRegion_split lo (r.toNat - 32 - lo.toNat) 32 (by omega)
  rw [show r.toNat - 32 - lo.toNat + 32 = r.toNat - lo.toNat by omega] at e1
  rw [e1]
  have ea : lo + BitVec.ofNat 64 (r.toNat - 32 - lo.toNat) = r - 32#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [ea]
  congr 1
  have e2 := memRegion_split (r - 32#64) 8 24 (by omega)
  have e3 := memRegion_split (r - 24#64) 8 16 (by omega)
  have e4 := memRegion_split (r - 16#64) 8 8 (by omega)
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by bv_omega] at e2
  rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by bv_omega] at e3
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega] at e4
  rw [show (32 : Nat) = 8 + 24 from rfl, e2, show (24 : Nat) = 8 + 16 from rfl, e3,
    show (16 : Nat) = 8 + 8 from rfl, e4]

theorem wrapC_post (x : Wrap.WrapArgs) (t s : MachineData) :
    Wrap.wrapC.post x t s = ((x.A ↦₆₄* clearStamps x.area) ∗ ((t.regs.r14.toBitVec + 532#64) ↦₃₂ 1#32) ∗
      ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.A)) := rfl

omit [XHost] in
/-- The area back from its lower part, the return slot and the three pushed words. -/
theorem stack_close {lo r : BitVec 64} (h : lo.toNat + 32 ≤ r.toNat) (a b c : BitVec 64) :
    (StackCells lo (r - 32#64) ∗ (memRegion (r - 32#64) 8 ∗ (((r - 24#64) ↦₆₄ a) ∗ (((r - 16#64) ↦₆₄ b) ∗
      ((r - 8#64) ↦₆₄ c))))) ⊢ StackCells lo r := by
  rw [stack4 h]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))

theorem kept_trans {t s : MachineData} (h1 h2 : Kept t s) (c : MachineData := t) : Kept t s :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

omit [XHost] in
theorem sub24_8 (r : BitVec 64) : r - 24#64 - 8#64 = r - 32#64 := by bv_omega

omit [XHost] in
theorem sub24_8' (r : BitVec 64) : r - 24#64 - 8 = r - 32#64 := by bv_omega

omit [XHost] in
theorem sat_open1 {α : Type} {A F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := sat_open1 hm; h a m hm'

omit [XHost] in
theorem sat_pure1 {φ : Prop} {A C F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem wpS_pure1 {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := sat_pure1 hm; h hφ m hm'

omit [XHost] in
theorem a24_8 (r : BitVec 64) : r + 24#64 - 8#64 = r + 16#64 := by bv_omega
omit [XHost] in
theorem a24_16 (r : BitVec 64) : r + 24#64 - 16#64 = r + 8#64 := by bv_omega
omit [XHost] in
theorem a24_24 (r : BitVec 64) : r + 24#64 - 24#64 = r := by bv_omega
omit [XHost] in
theorem a24_32 (r : BitVec 64) : r + 24#64 - 32#64 = r - 8#64 := by bv_omega
omit [XHost] in
theorem sub8_lit (r : BitVec 64) : r - 8 = r - 8#64 := rfl

/-! ## The ends -/

/-- The return of `inst_lparams`. -/
theorem top_ret {V : Tables} {x : LPArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg) (vi' : V.Img) (gen' : BitVec 32) (ws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : instLPW memoAlways x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep x.st st' x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' gen' ws' ∗ R)) :
    (ilpC V).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right gen' (Entails.sepExists_right ws' (SepProp.pure_intro hres)))))

/-! ## The regions -/

/-! ## The contract is met -/

end ConLecheX86.Prove.F5c.ILPTop
