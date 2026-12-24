import ConLecheX86.F2.Prove.F9.ArmsRead
import ConLecheX86.F2.Prove.F9.ArmsCode2
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.ArmsReadR
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of kindC Cells StackCells RecArgs room exit_tail ends_tail)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt DeclAt CVAt LpsAt declTag quotCode)

namespace ConLecheX86.F2.Prove.F9.Arms.CheckAxiom
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

def code : Program := ConLecheX86.F2.Prove.F9.Arms.Code.b_check_axiom ++ ConLecheX86.F2.Prove.F9.Arms.Code.b_check_axiom__ccv ++ ConLecheX86.F2.Prove.F9.Arms.Code.b_check_axiom__ofred ++
  ConLecheX86.F2.Prove.F9.Arms.Code.b_check_axiom__ofred1 ++ ConLecheX86.F2.Prove.F9.Arms.Code.b_check_axiom__rest ++ ConLecheX86.F2.Prove.F9.Arms.Code.b_check_axiom__install ++ ConLecheX86.F2.Prove.F9.Arms.Code.b_check_axiom__ret

variable [XHost] (A : ArmsIR)

inductive Cut | entry

/-! ## DECL record `k`'s words 1 and 2 as four u32 cells -/

omit [XHost] in
theorem pts64_halves (a v : BitVec 64) :
    (a ↦₆₄ v) = ((a ↦₃₂ v.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ v.extractLsb' 32 32)) := by
  rw [pointsTo64_eq, pointsTo32_eq, pointsTo32_eq]
  have e := pointsToBytes_append a
    [(v.extractLsb' 0 32).extractLsb' 0 8, (v.extractLsb' 0 32).extractLsb' 8 8,
      (v.extractLsb' 0 32).extractLsb' 16 8, (v.extractLsb' 0 32).extractLsb' 24 8]
    [(v.extractLsb' 32 32).extractLsb' 0 8, (v.extractLsb' 32 32).extractLsb' 8 8,
      (v.extractLsb' 32 32).extractLsb' 16 8, (v.extractLsb' 32 32).extractLsb' 24 8]
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at e
  rw [show a + BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1) = a + 4#64 by rfl] at e
  rw [← e]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    lia

/-- The DECL words but record `k`'s words 1 and 2. -/
def recRest (db : BitVec 64) (dw : List (BitVec 64)) (k : Nat) : SepProp :=
  (db ↦₆₄* dw.take (4 * k + 1)) ∗ ((db + BitVec.ofNat 64 (8 * (4 * k + 3))) ↦₆₄* dw.drop (4 * k + 3))

omit [XHost] in
theorem rec_split (db e : BitVec 64) (dw : List (BitVec 64)) (k : Nat) (hw : 4 * k + 3 ≤ dw.length)
    (_hk : 32 * k + 32 < 2 ^ 64) (he : db + BitVec.ofNat 64 (32 * k) = e) :
    (db ↦₆₄* dw) = ((e + 8#64) ↦₃₂ (dw.getD (4 * k + 1) 0#64).extractLsb' 0 32) ∗
      ((e + 12#64) ↦₃₂ (dw.getD (4 * k + 1) 0#64).extractLsb' 32 32) ∗
      ((e + 16#64) ↦₃₂ (dw.getD (4 * k + 2) 0#64).extractLsb' 0 32) ∗
      ((e + 20#64) ↦₃₂ (dw.getD (4 * k + 2) 0#64).extractLsb' 32 32) ∗ recRest db dw k := by
  rw [WordList.words_cell db dw (4 * k + 1) (by lia)]
  have hd : dw.drop (4 * k + 1 + 1) = dw.getD (4 * k + 2) 0#64 :: dw.drop (4 * k + 3) := by
    rw [List.drop_eq_getElem_cons (by lia), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia)]
    rfl
  rw [hd, pointsToWords64_cons, pts64_halves, pts64_halves]
  have a1 : db + BitVec.ofNat 64 (8 * (4 * k + 1)) = e + 8#64 := by
    rw [← he]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have a2 : e + 8#64 + 4#64 = e + 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : e + 8#64 + 8#64 = e + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : e + 16#64 + 4#64 = e + 20#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a5 : e + 16#64 + 8#64 = db + BitVec.ofNat 64 (8 * (4 * k + 3)) := by
    rw [← he]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [a1, a2, a3, a4, a5]
  simp only [recRest]
  ac_rfl

omit [XHost] in
theorem lo32_eq (w : BitVec 64) : (w.extractLsb' 0 32).toNat = w.toNat % 2 ^ 32 := by
  simp [BitVec.extractLsb'_toNat]

omit [XHost] in
theorem hi32_eq (w : BitVec 64) : (w.extractLsb' 32 32).toNat = w.toNat / 2 ^ 32 := by
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  exact Nat.mod_eq_of_lt (by lia)

omit [XHost] in
theorem zx_lo (w : BitVec 64) : (BitVec.setWidth 64 (w.extractLsb' 0 32)).toNat = w.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_setWidth, lo32_eq]; exact Nat.mod_eq_of_lt (by lia)

omit [XHost] in
/-- The lps list's address as the code computes it: `S_BLOCK_BASE + (w1 >> 32 << 3)`. -/
theorem blk_L (bb w : BitVec 64) :
    bb + BitVec.setWidth 64 (w.extractLsb' 32 32) <<< 3 = bb + BitVec.ofNat 64 (8 * (w.toNat / 2 ^ 32)) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  have h1 : w.toNat / 2 ^ 32 < 2 ^ 32 := by lia
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hi32_eq, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  lia

omit [XHost] in
theorem axiom_of_tag {r : DeclH} (h : declTag r = 1) : ∃ cv, r = .axiomDecl cv := by
  cases r <;> simp_all [declTag]

omit [XHost] in
theorem split8 (a b : BitVec 64) (n : Nat) (hb : a + 8#64 = b) (hn : 8 + n ≤ 2 ^ 64) :
    memRegion a (8 + n) = memRegion a 8 ∗ memRegion b n := by
  rw [memRegion_split a 8 n hn, ← hb]

omit [XHost] in
/-- The 48 bytes below `r` (the arm's frame: four pushes, the pad, the call's return slot) as six cells. -/
theorem region48 (r : BitVec 64) :
    memRegion (r - 48#64) 48 = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗
      memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  calc memRegion (r - 48#64) 48 = memRegion (r - 48#64) (8 + 40) := rfl
    _ = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) (8 + 32) := split8 _ _ _ (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide)
    _ = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) (8 + 24) := by
        rw [split8 _ (r - 32#64) _ (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide)]
    _ = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗
          memRegion (r - 24#64) (8 + 16) := by
        rw [split8 _ (r - 24#64) _ (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide)]
    _ = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗
          memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) (8 + 8) := by
        rw [split8 _ (r - 16#64) _ (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide)]
    _ = _ := by rw [split8 _ (r - 8#64) _ (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide)]

/-- A `wpS` goal may assume its memory assertion of one memory (the interface repair's satisfiable frames). -/
theorem wpS_mem_intro {p Q E s M} (h : ∀ m, M m → wpS p Q E s M) : wpS p Q E s M :=
  fun m hm => h m hm m hm

omit [XHost] in
/-- A well-known name's slot of the H area. -/
theorem hok_at {wk : Wk} {hs : List (BitVec 32)} (h : HOK wk hs) (k : WkN) (i : Nat) (hi : k.idx = i) :
    i < hs.length ∧ (hs.getD i 0#32).toNat = wk.get k := hi ▸ h k

/-- A slot of the H area may be read. -/
theorem slot_rd {S : BitVec 64} {n : Nat} (h : RdOK (S + 8192#64) (4 * n)) (i : Nat) (hi : i < n) (o : Nat)
    (ho : 8192 + 4 * i = o) : RdOK (S + BitVec.ofNat 64 o) 4 := by
  have := h.sub (4 * i) 4 (by lia)
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at this
  rw [← ho]; exact this

omit [XHost] in
theorem nameIs_eq (wk : Wk) (h : Handle) (k : WkN) : nameIs wk h k = (h == wk.get k) := rfl

omit [XHost] in
/-- The text's name test is the model's `nameIs`. -/
theorem name_cmp {u v : BitVec 32} {wk : Wk} {k : WkN} {n : Nat} (hu : u.toNat = n) (hv : v.toNat = wk.get k) :
    (u == v) = nameIs wk n k := by
  rw [nameIs_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h; rw [← hu, ← hv, h]
  · intro h; apply BitVec.eq_of_toNat_eq; rw [hu, hv, h]

/-! ## The model side: the branches of `axiomM` -/

section Model

variable {C : CoreI} {K : ColdI C} {cv : CValH} {σ σ1 σ' : DS C}

omit [XHost] in
theorem axM_quot (h : nameIs σ.wk cv.name .quotSoundName = true) : axiomMR C K cv σ = quotM C K .sound cv σ := by
  simp only [axiomMR, h, ↓reduceIte]

omit [XHost] in
theorem axM_std (hq : nameIs σ.wk cv.name .quotSoundName = false)
    (h1 : liftC C (checkConstantValAtR C K (view σ) cv false false true) σ = .ok ((), σ1))
    (h2 : K.stdAxiomOkH (C.store σ1.core) σ1.wk (view σ1) cv = some true)
    (h3 : installH C (.axiomInfo cv) σ1 = .ok ((), σ')) : axiomMR C K cv σ = .ok ((), σ') := by
  simp only [axiomMR, checkConstantValMR, hq, Bool.false_eq_true, ↓reduceIte, h1]
  simp only [view] at h2
  rw [h2]; exact h3

omit [XHost] in
theorem axM_trust (hq : nameIs σ.wk cv.name .quotSoundName = false)
    (h1 : liftC C (checkConstantValAtR C K (view σ) cv false false true) σ = .ok ((), σ1))
    (h2 : K.stdAxiomOkH (C.store σ1.core) σ1.wk (view σ1) cv = some false)
    (ht : nameIs σ1.wk cv.name .trustCompilerName = true)
    (h4 : K.trustCompilerOkH (C.store σ1.core) σ1.wk (view σ1) cv = some true)
    (h3 : installH C (.axiomInfo cv) σ1 = .ok ((), σ')) : axiomMR C K cv σ = .ok ((), σ') := by
  simp only [axiomMR, checkConstantValMR, hq, Bool.false_eq_true, ↓reduceIte, h1]
  simp only [view] at h2 h4
  rw [h2]; simp only [ht, ↓reduceIte]; rw [h4]; exact h3

omit [XHost] in
theorem axM_ofred (hq : nameIs σ.wk cv.name .quotSoundName = false)
    (h1 : liftC C (checkConstantValAtR C K (view σ) cv false false true) σ = .ok ((), σ1))
    (h2 : K.stdAxiomOkH (C.store σ1.core) σ1.wk (view σ1) cv = some false)
    (ht : nameIs σ1.wk cv.name .trustCompilerName = false)
    (ho : (nameIs σ1.wk cv.name .ofReduceNatName || nameIs σ1.wk cv.name .ofReduceBoolName) = true)
    (h4 : K.ofReduceAxOkH (C.store σ1.core) σ1.wk (view σ1) cv = some true)
    (h3 : installH C (.axiomInfo cv) σ1 = .ok ((), σ')) : axiomMR C K cv σ = .ok ((), σ') := by
  simp only [axiomMR, checkConstantValMR, hq, Bool.false_eq_true, ↓reduceIte, h1]
  simp only [view] at h2 h4
  rw [h2]; simp only [ht, ho, Bool.false_eq_true, ↓reduceIte]; rw [h4]; exact h3

omit [XHost] in
theorem axM_sorry (hq : nameIs σ.wk cv.name .quotSoundName = false)
    (h1 : liftC C (checkConstantValAtR C K (view σ) cv false false true) σ = .ok ((), σ1))
    (h2 : K.stdAxiomOkH (C.store σ1.core) σ1.wk (view σ1) cv = some false)
    (ht : nameIs σ1.wk cv.name .trustCompilerName = false)
    (ho : (nameIs σ1.wk cv.name .ofReduceNatName || nameIs σ1.wk cv.name .ofReduceBoolName) = false)
    (hp : (nameIs σ1.wk cv.name .propextName || nameIs σ1.wk cv.name .choiceName) = false)
    (hs : nameIs σ1.wk cv.name .sorryAxName = true) : axiomMR C K cv σ = .ok ((), σ1) := by
  simp only [axiomMR, checkConstantValMR, hq, Bool.false_eq_true, ↓reduceIte, h1]
  simp only [view] at h2
  rw [h2]; simp only [ht, ho, hp, hs, Bool.false_eq_true, ↓reduceIte]

end Model

theorem kind_axiom (cv : CValH) (σ : DS A.C) : A.toIface.P.kind (.axiomDecl cv) σ = axiomMR A.C A.K cv σ := rfl

/-! ## The ends of the arm's contract -/

omit [XHost] in
/-- `outcome_tail` with the callee's post ENTAILING the caller's (not equal to it). -/
theorem outcome_tail' {α β : Type} {c : Contract α} {c' : Contract β} {d : Nat} {x : α} {y : β} {R : SepProp}
    {ra : Int64} {t s : MachineData} {st : MachineState} (h : c.Outcome d x R ra s st)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hpost : ∀ v, c.post x s.noMem v ⊢ c'.post y t.noMem v)
    (hres : ∀ v, c.res x s.noMem v → c'.res y t.noMem v)
    (hends : ∀ a v, c.ends x s.noMem a v → c'.ends y t.noMem a v) : c'.Outcome d y R ra t st := by
  rcases h with ⟨hpc, ⟨hr1, hr2, hr3, hr4⟩, hk, hres'⟩ | ⟨he, hm⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsaved
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hr3
    refine Or.inl ⟨hpc, ⟨by rw [hr1, hsp], hr2, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4,
      b5.trans a5, b6.trans a6⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hkept hk, hres _ hres'⟩
    rw [← hsp]
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h2 => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h3 => Satisfies.mono (sepConj_mono_left (hpost _)) h3) h2) hr4
  · exact Or.inr ⟨hends _ _ he, hm⟩

/-- **A return** of the arm: the kind's answer, the cells of the new state and the stack area as at the entry. -/
theorem kind_ret {x : ConLecheX86.Prove.F9.Decl.KArgs A.toIface} {R : SepProp} {ra : Int64} {t st : MachineData}
    {σ' : DS A.C} {g' : A.G}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : A.toIface.P.kind x.r x.σ = .ok ((), σ')) (hg : A.Grows x.σ x.g σ' g')
    (hmem : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((ACellsR A x.S x.B x.d σ' g' ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (armCR A 1).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono ?_ hmem
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 = emp from memRegion_zero _, emp_sepConj]
  refine sepConj_mono_left ?_
  show _ ⊢ ∃∗ p : DS A.C × A.G, ⌜A.toIface.P.kind x.r x.σ = .ok ((), p.1) ∧ A.Grows x.σ x.g p.1 p.2⌝ ∗
    (ACellsR A x.S x.B x.d p.1 p.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  refine entails_trans ?_ (sepExists_intro (σ', g'))
  exact pure_intro ⟨hm, hg⟩

omit [XHost] in
/-- The memory at the arm's `retq`: the frame's six cells (four popped pushes, the pad, the calls' return slot) back
into the stack area. -/
theorem ret_frame {m : DataMem} {r lo : BitVec 64} {X R : SepProp} {ra v1 v2 v3 v4 : BitVec 64}
    (hm : m ⊨ memRegion (r - 48#64) 8 ∗ (X ∗ memRegion lo ((r - 48#64).toNat - lo.toNat)) ∗
      ((r - 32#64) ↦₆₄ v4) ∗ ((r - 24#64) ↦₆₄ v3) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 8#64) ↦₆₄ v1) ∗
      (r ↦₆₄ ra) ∗ memRegion (r - 40#64) 8 ∗ R)
    (hlo : lo.toNat + 48 ≤ r.toNat) :
    m ⊨ (r ↦₆₄ ra) ∗ ((X ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) := by
  rw [stack_split lo r 48 hlo, region48]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _))))))) hm
  refine Satisfies.mono (X86WP.Heap.Entails.of_eq (by ac_rfl)) hm'

def cuts (x : ConLecheX86.Prove.F9.Decl.KArgs A.toIface) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts Cut where
  lab | .entry => "check_axiom"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (armCR A 1).args x s ∧ (armCR A 1).acc x s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((armCR A 1).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hfv : AtDeclR A) (hkd : KeepsDeclR A)
    (hQ : (qaCR A).Meets 0 (Kraken.Labels.label! "quot_arm"))
    (hC : (ccvCR A).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hS : (stdAxCR A).Meets 0 (Kraken.Labels.label! "std_axiom_ok"))
    (hT : (trustCR A).Meets 0 (Kraken.Labels.label! "trust_compiler_ok"))
    (hO : (ofRedCR A).Meets 0 (Kraken.Labels.label! "of_reduce_ax_ok"))
    (hIn : (installCR A 1).Meets 0 (Kraken.Labels.label! "env_install_axiom"))
    (x : ConLecheX86.Prove.F9.Decl.KArgs A.toIface) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts A x R ra t).Region ((armCR A 1).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨⟨h14, h15, hdi, hkn, hk32, hshape, ⟨hat, -⟩, hRL, hlo, hroom, hcurOK⟩, htag⟩,
    ⟨⟨hacc, hdacc⟩, hsa⟩, hal⟩ := hpre
  have hlive := rl_liveR A hRL
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  obtain ⟨cv, hr⟩ := axiom_of_tag (htag 1 rfl)
  have hdn : ((A.C.store x.σ.core).decNs cv.lps).isSome := decD_lps (A.rl_dec hRL) (Or.inl hr)
  have epre : (armCR A 1).pre x t.noMem = (DeclCells x.S x.d ∗ A.V x.S x.B x.σ x.g) ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) := rfl
  obtain ⟨hs, FV, hV, hHOK, hHrd⟩ := A.harea x.S x.B x.σ x.g ⟨m, _, Satisfies.mono (by rw [epre]; xent) hmem⟩
  rw [epre, DeclCells, hV, ← h14, ← hsp]
  have hr1080 : RdOK (s.regs.r14.toBitVec + 1080#64) 8 := by
    rw [h14]; exact RdOK.of_wr (hdacc.1.sub 1080 8 (by lia))
  have hw : 4 * x.k + 4 ≤ x.d.dw.length := by
    obtain ⟨h1, h2, h3⟩ := hshape; lia
  have hk2 : 32 * x.k + 32 < 2 ^ 64 := by lia
  have hea : x.d.db + BitVec.ofNat 64 (32 * x.k) =
      x.d.db + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 5 := by
    rw [hdi]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    lia
  have hrd : ∀ o, o + 4 ≤ 32 →
      RdOK (x.d.db + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 5 + BitVec.ofNat 64 o) 4 := by
    intro o ho
    rw [← hea, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact (hdacc.2.1.sub _ 4 (by lia))
  have hrw1 := hrd 8 (by lia)
  have hrw12 := hrd 12 (by lia)
  have hrw16 := hrd 16 (by lia)
  rw [rec_split x.d.db _ x.d.dw x.k (by lia) hk2 hea]
  have hslot := hok_at hHOK .quotSoundName 15 rfl
  have hr8252 : RdOK (s.regs.r14.toBitVec + 8252#64) 4 := by
    rw [h14]; exact slot_rd (hHrd hacc) 15 hslot.1 8252 rfl
  have hroom' : x.lo.toNat + 4096 ≤ s.regs.rsp.toBitVec.toNat := hroom
  rw [stack_split x.lo s.regs.rsp.toBitVec 48 (by lia), region48]
  obtain ⟨hrd48, hwr48⟩ : StackAt 48 s.regs.rsp.toBitVec := hsa.guard (by lia)
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hr1112 : RdOK (s.regs.r14.toBitVec + 1112#64) 8 := by
    rw [h14]; exact RdOK.of_wr (hdacc.1.sub 1112 8 (by lia))
  have hat0 := hat
  have hlive0 := hlive
  rw [hr] at hat hlive
  obtain ⟨hname, hlps, hty⟩ := hat.2.1
  have hn32 := A.live_lt hlive.1.1
  have ht32 := A.live_lt hlive.2.1
  have hLps := A.lps_at x.S x.B x.d _ _ hshape hlps
  have hsa48 : StackArea x.lo (s.regs.rsp.toBitVec - 48#64) := hsa.below (n := 48) (by lia)
  have hn48 : x.lo.toNat + 2096 ≤ (s.regs.rsp.toBitVec - 48#64).toNat := by
    have := s.regs.rsp.toBitVec.isLt; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  have hstk48 : StackAt 0 (s.regs.rsp.toBitVec - 48#64) := hsa48.guard (by lia)
  have h48 : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsi : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 64 x.k := by
    rw [hdi]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hnm : ∀ {w : Wk} {u v : BitVec 32} {k : WkN}, u = BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.k + 1) 0#64) →
      v.toNat = w.get k → (u == v) = nameIs w cv.name k := by
    intro w u v k hu hv; subst hu; exact name_cmp ((lo32_eq _).trans hname) hv
  have hq15 : (BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.k + 1) 0#64) == hs.getD 15 0#32) =
      nameIs x.σ.wk cv.name .quotSoundName := by
    have e := hslot.2; rw [hfv x.σ x.g] at e; exact hnm rfl e
  xrun hk
  ·
    rename_i heq
    have hq : nameIs x.σ.wk cv.name .quotSoundName = true := by rw [← hq15]; exact beq_iff_eq.mpr heq
    refine exit_tail (c := qaCR A) (x := (⟨x.S, x.B, x.d, x.σ, x.g, x.lo, ⟨x.k, x.r, .sound, cv⟩⟩ : AArgsR A QRec))
      (R := R) (ra := ra) hQ (by decide) (fun m hm => ?_) hal hdf ?_ ?_ ?_
      (fun m st _ h => Or.inl (outcome_tail' h hsp hsaved hkept ?_ (fun _ _ => trivial)
        (ends_tail h14' h15' hkept)))
    · simp only [qaCR, amCR, ACellsR, MachineData.noMem]
      rw [memRegion_zero, emp_sepConj, DeclCells, hV, rec_split x.d.db _ x.d.dw x.k (by lia) hk2 hea, ← h14,
        stack_split x.lo s.regs.rsp.toBitVec 48 (by lia), region48]
      xsep hm
    · simp only [qaCR, amCR, MachineData.noMem]
      refine ⟨h14, h15, ⟨rfl, hsi, hk32, ⟨hkn, hshape, hat0, hlive0⟩, Or.inr ⟨trivial, hr⟩, hdn⟩, hlo, ?_⟩
      simp only [qaNeed, calleeNeed]; lia
    · simp only [qaCR, amCR, MachineData.noMem]
      exact ⟨⟨hacc, hdacc⟩, hsa⟩
    · exact hsa.guard (by lia)
    · intro v
      simp only [qaCR, amCR, MachineData.noMem]
      refine sepExists_elim (fun _ => sepExists_elim (fun p => pure_elim (fun ⟨hm, _, hg⟩ => ?_)))
      show _ ⊢ ∃∗ p : DS A.C × A.G, ⌜A.toIface.P.kind x.r x.σ = .ok ((), p.1) ∧ A.Grows x.σ x.g p.1 p.2⌝ ∗
        (ACellsR A x.S x.B x.d p.1 p.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
      refine entails_trans ?_ (sepExists_intro p)
      rw [← hsp]
      refine pure_intro ⟨?_, hg⟩
      rw [hr]; exact (kind_axiom A cv x.σ).trans ((axM_quot hq).trans hm)
  xcallHe hC with (⟨x.S, x.B, x.d, x.σ, x.g, x.lo,
      ⟨cv, x.d.bb + BitVec.ofNat 64 (8 * ((x.d.dw.getD (4 * x.k + 1) 0#64).toNat / 2 ^ 32)), false, false, true⟩⟩ :
      AArgsR A CcvArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ccvCR, amCR, ACellsR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero, DeclCells, hV, rec_split x.d.db _ x.d.dw x.k (by lia) hk2 hea, ← h14]
    xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [ccvCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    refine ⟨h14, h15, ⟨?_, blk_L _ _, ?_, by decide, hLps, hlive, hdn⟩, hlo, by simp only [ccvNeed, calleeNeed]; lia⟩
    · rw [zx_lo]; exact hname
    · rw [zx_lo, ← hty]; exact Nat.mod_eq_of_lt (hty ▸ ht32)
  case hacc =>
    simp only [ccvCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hdacc⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s1 _
  simp only [ccvCR, amCR]
  refine wpS_open2 (fun v1 p1 hp => ?_)
  obtain ⟨hm1, -, hg1⟩ := hp
  have hlv1 : CVLiveR A p1.1 cv := ConLecheX86.F2.Prove.F9.Arms.CVLiveR.grows A hg1 hlive
  have hdn1 : ((A.C.store p1.1.core).decNs cv.lps).isSome := A.ns_grows hg1 hdn
  have hlo1 := A.lo_grows _ _ _ _ _ hg1 hlo
  rw [ACellsR, DeclCells, rec_split x.d.db _ x.d.dw x.k (by lia) hk2 hea, ← h14]
  xrun hk
  xcallHe hS with (⟨x.S, x.B, x.d, p1.1, p1.2, x.lo,
      ⟨cv, x.d.bb + BitVec.ofNat 64 (8 * ((x.d.dw.getD (4 * x.k + 1) 0#64).toNat / 2 ^ 32))⟩⟩ :
      AArgsR A CvL) (frame := F2)
  case hd => decide
  case hmem =>
    simp only [stdAxCR, amCR, ACellsR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero, DeclCells, rec_split x.d.db _ x.d.dw x.k (by lia) hk2 hea, ← h14]
    xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [stdAxCR, amCR, regsNLTR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    refine ⟨h14, h15, ⟨?_, blk_L _ _, ?_, hLps, hlv1, hdn1⟩, hlo1, by simp only [calleeNeed]; lia⟩
    · rw [zx_lo]; exact hname
    · rw [zx_lo, ← hty]; exact Nat.mod_eq_of_lt (hty ▸ ht32)
  case hacc =>
    simp only [stdAxCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hdacc⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s2 _
  simp only [stdAxCR, amCR]
  refine wpS_open2 (fun b2 p2 hp => ?_)
  obtain ⟨hm2, hr2, hg2⟩ := hp
  obtain ⟨hstd, hp2⟩ := pureChk_ok hm2
  have hlv2 : CVLiveR A p2.1 cv := ConLecheX86.F2.Prove.F9.Arms.CVLiveR.grows A hg2 hlv1
  have hdn2 : ((A.C.store p2.1.core).decNs cv.lps).isSome := A.ns_grows hg2 hdn1
  have hlo2 := A.lo_grows _ _ _ _ _ hg2 hlo1
  refine wpS_mem_intro (fun m2 hmem2 => ?_)
  obtain ⟨hs2, FV2, hV2, hHOK2, hHrd2⟩ :=
    A.harea x.S x.B p2.1 p2.2 ⟨m2, _, Satisfies.mono (by simp only [ACellsR]; xent) hmem2⟩
  have q56 := hok_at hHOK2 .trustCompilerName 56 rfl
  have q59 := hok_at hHOK2 .ofReduceNatName 59 rfl
  have q60 := hok_at hHOK2 .ofReduceBoolName 60 rfl
  have q46 := hok_at hHOK2 .propextName 46 rfl
  have q47 := hok_at hHOK2 .choiceName 47 rfl
  have q24 := hok_at hHOK2 .sorryAxName 24 rfl
  have hr8416 : RdOK (s.regs.r14.toBitVec + 8416#64) 4 := by rw [h14]; exact slot_rd (hHrd2 hacc) 56 q56.1 _ rfl
  have hr8428 : RdOK (s.regs.r14.toBitVec + 8428#64) 4 := by rw [h14]; exact slot_rd (hHrd2 hacc) 59 q59.1 _ rfl
  have hr8432 : RdOK (s.regs.r14.toBitVec + 8432#64) 4 := by rw [h14]; exact slot_rd (hHrd2 hacc) 60 q60.1 _ rfl
  have hr8376 : RdOK (s.regs.r14.toBitVec + 8376#64) 4 := by rw [h14]; exact slot_rd (hHrd2 hacc) 46 q46.1 _ rfl
  have hr8380 : RdOK (s.regs.r14.toBitVec + 8380#64) 4 := by rw [h14]; exact slot_rd (hHrd2 hacc) 47 q47.1 _ rfl
  have hr8288 : RdOK (s.regs.r14.toBitVec + 8288#64) 4 := by rw [h14]; exact slot_rd (hHrd2 hacc) 24 q24.1 _ rfl
  cases v1
  simp only [fvxR] at hm1 hstd
  rw [hfv x.σ x.g] at hm1
  rw [hfv p1.1 p1.2] at hstd
  have hdec1 : (A.C.store p1.1.core).decl = (A.C.store x.σ.core).decl := (hkd.1 _ _ _ _ _ _ _ _ hm1).1
  have henv1 : p1.1.env = x.σ.env := (hkd.1 _ _ _ _ _ _ _ _ hm1).2
  have hqf : (BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.k + 1) 0#64) == hs.getD 15 0#32) = false := by
    assumption
  rw [hq15] at hqf
  have hwk1 : p1.1.wk = x.σ.wk := by rw [(liftC_ok hm1).2]
  simp only [resZ, afterCall] at hr2
  have cq : ∀ (i : Nat) (K : WkN), K.idx = i →
      (BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.k + 1) 0#64) == hs2.getD i 0#32) = nameIs p1.1.wk cv.name K := by
    intro i K hi
    have e := (hok_at hHOK2 K i hi).2
    rw [hfv p2.1 p2.2] at e
    rw [← hp2]; exact hnm rfl e
  have hrl_p2 : RecLiveR A p2.1 x.r := by rw [hr]; exact hlv2
  have hlo_p2 := hlo2
  have hD : x.d.db + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 5 =
      x.d.db + BitVec.ofNat 64 (32 * x.k) := hea.symm
  rw [ACellsR, DeclCells, hV2, rec_split x.d.db _ x.d.dw x.k (by lia) hk2 hea, ← h14]
  xrun hk
  ·
    have hb2 : b2 = false := by
      have h0 : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
      cases b2
      · rfl
      · exact absurd h0 (hr2.2 rfl)
    subst hb2
    have h56 : BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.k + 1) 0#64) = hs2.getD 56 0#32 := by assumption
    have h56' := beq_iff_eq.mpr h56
    rw [cq 56 .trustCompilerName rfl] at h56'
    xcallHe hT with (⟨x.S, x.B, x.d, p2.1, p2.2, x.lo,
        ⟨cv, x.d.bb + BitVec.ofNat 64 (8 * ((x.d.dw.getD (4 * x.k + 1) 0#64).toNat / 2 ^ 32))⟩⟩ :
        AArgsR A CvL) (frame := F3)
    case hd => decide
    case hmem =>
      simp only [trustCR, amCR, ACellsR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h48, memRegion_zero, DeclCells, hV2, rec_split x.d.db _ x.d.dw x.k (by lia) hk2 hea, ← h14]
      xnormt; xent
    case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [trustCR, amCR, regsNLTR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      refine ⟨h14, h15, ⟨?_, blk_L _ _, ?_, hLps, hlv2, hdn2⟩, hlo2, by simp only [calleeNeed]; lia⟩
      · rw [zx_lo]; exact hname
      · rw [zx_lo, ← hty]; exact Nat.mod_eq_of_lt (hty ▸ ht32)
    case hacc =>
      simp only [trustCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨⟨hacc, hdacc⟩, hsa48⟩
    case hstk => simp only [Reg64s.get64, h48]; exact hstk48
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
    intro s3 _
    simp only [trustCR, amCR]
    refine wpS_open2 (fun b3 p3 hp => ?_)
    obtain ⟨hm3, hr3, hg3⟩ := hp
    obtain ⟨hck, hp3⟩ := pureChk_ok hm3
    simp only [resZ, afterCall] at hr3
    simp only [fvxR] at hck
    rw [hfv p2.1 p2.2] at hck
    have hrl_p3 : RecLiveR A p3.1 x.r := by rw [hr, hp3]; exact hlv2
    have hlo_p3 := A.lo_grows _ _ _ _ _ hg3 hlo2
    xrun hk
    all_goals try (xend; exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' rfl hkept, by xdrop hm⟩)
    have hb3 : b3 = true := by
      have h0 : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
      exact hr3.1 (by simpa using h0)
    subst hb3
    xcallHe hIn with (⟨x.S, x.B, x.d, p3.1, p3.2, x.lo, ⟨x.k, x.r⟩⟩ : AArgsR A RecK) (frame := F_p4)
    case hd => decide
    case hmem =>
      simp only [installCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h48, memRegion_zero]
      xnormt; xent
    case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [installCR, amCR, regsDR, RecOKR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨h14, h15, ⟨⟨hD, hk32, hkn, hshape, hat0, hrl_p3⟩, htag 1 rfl,
        installFresh_of_ccvR hm1 rfl (by rw [hp3, hp2]; exact henv1) (by rw [hp3, hp2]; exact hdec1)
          (fun c hc => by rw [hr] at hc; cases hc; rfl),
        by rw [hp3]; exact A.decD_grows (A.grows_trans hg1 hg2) (A.rl_dec hRL)⟩,
        hlo_p3, by simp only [calleeNeed]; lia⟩
    case hacc =>
      simp only [installCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨⟨hacc, hdacc⟩, hsa48⟩
    case hstk => simp only [Reg64s.get64, h48]; exact hstk48
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
    intro s_p4 _
    simp only [installCR, amCR]
    refine wpS_open2 (fun v_p4 p4 hp => ?_)
    obtain ⟨hmI, -, hgI⟩ := hp
    cases v_p4
    rw [hr] at hmI
    simp only [installCI] at hmI
    xrun hk
    xend
    refine kind_ret A (σ' := p4.1) (g' := p4.2) ?_ rfl hsaved hkept ?_ ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · rw [hr]; exact (kind_axiom A cv x.σ).trans (axM_trust hqf hm1 hstd h56' (by rw [← hp2]; exact hck) (by rw [← hp2, ← hp3]; exact hmI))
    · exact A.grows_trans hg1 (A.grows_trans hg2 (A.grows_trans hg3 hgI))
    · rw [← hsp]; exact ret_frame hm (by lia)
  ·
    have hb2 : b2 = true := by
      have h0 : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
      exact hr2.1 (by simpa using h0)
    subst hb2
    xcallHe hIn with (⟨x.S, x.B, x.d, p2.1, p2.2, x.lo, ⟨x.k, x.r⟩⟩ : AArgsR A RecK) (frame := F_p3)
    case hd => decide
    case hmem =>
      simp only [installCR, amCR, ACellsR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h48, memRegion_zero, DeclCells, hV2, rec_split x.d.db _ x.d.dw x.k (by lia) hk2 hea, ← h14]
      xnormt; xent
    case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [installCR, amCR, regsDR, RecOKR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨h14, h15, ⟨⟨hD, hk32, hkn, hshape, hat0, hrl_p2⟩, htag 1 rfl,
        installFresh_of_ccvR hm1 rfl (by rw [hp2]; exact henv1) (by rw [hp2]; exact hdec1)
          (fun c hc => by rw [hr] at hc; cases hc; rfl),
        A.decD_grows (A.grows_trans hg1 hg2) (A.rl_dec hRL)⟩,
        hlo_p2, by simp only [calleeNeed]; lia⟩
    case hacc =>
      simp only [installCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨⟨hacc, hdacc⟩, hsa48⟩
    case hstk => simp only [Reg64s.get64, h48]; exact hstk48
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
    intro s_p3 _
    simp only [installCR, amCR]
    refine wpS_open2 (fun v_p3 p3 hp => ?_)
    obtain ⟨hmI, -, hgI⟩ := hp
    cases v_p3
    rw [hr] at hmI
    simp only [installCI] at hmI
    xrun hk
    xend
    refine kind_ret A (σ' := p3.1) (g' := p3.2) ?_ rfl hsaved hkept ?_ ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · rw [hr]; exact (kind_axiom A cv x.σ).trans (axM_std hqf hm1 hstd (hp2 ▸ hmI))
    · exact A.grows_trans hg1 (A.grows_trans hg2 hgI)
    · rw [← hsp]; exact ret_frame hm (by lia)
  ·
    have hb2 : b2 = false := by
      have h0 : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
      cases b2
      · rfl
      · exact absurd h0 (hr2.2 rfl)
    subst hb2
    have h56 : (BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.k + 1) 0#64) == hs2.getD 56 0#32) = false := by
      assumption
    have h59 : BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.k + 1) 0#64) = hs2.getD 59 0#32 := by assumption
    have h59' := beq_iff_eq.mpr h59
    rw [cq 56 .trustCompilerName rfl] at h56
    rw [cq 59 .ofReduceNatName rfl] at h59'
    xcallHe hO with (⟨x.S, x.B, x.d, p2.1, p2.2, x.lo,
        ⟨cv, x.d.bb + BitVec.ofNat 64 (8 * ((x.d.dw.getD (4 * x.k + 1) 0#64).toNat / 2 ^ 32))⟩⟩ :
        AArgsR A CvL) (frame := F3)
    case hd => decide
    case hmem =>
      simp only [ofRedCR, amCR, ACellsR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h48, memRegion_zero, DeclCells, hV2, rec_split x.d.db _ x.d.dw x.k (by lia) hk2 hea, ← h14]
      xnormt; xent
    case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [ofRedCR, amCR, regsNLTR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      refine ⟨h14, h15, ⟨?_, blk_L _ _, ?_, hLps, hlv2, hdn2⟩, hlo2, by simp only [calleeNeed]; lia⟩
      · rw [zx_lo]; exact hname
      · rw [zx_lo, ← hty]; exact Nat.mod_eq_of_lt (hty ▸ ht32)
    case hacc =>
      simp only [ofRedCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨⟨hacc, hdacc⟩, hsa48⟩
    case hstk => simp only [Reg64s.get64, h48]; exact hstk48
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
    intro s3 _
    simp only [ofRedCR, amCR]
    refine wpS_open2 (fun b3 p3 hp => ?_)
    obtain ⟨hm3, hr3, hg3⟩ := hp
    obtain ⟨hck, hp3⟩ := pureChk_ok hm3
    simp only [resZ, afterCall] at hr3
    simp only [fvxR] at hck
    rw [hfv p2.1 p2.2] at hck
    have hrl_p3 : RecLiveR A p3.1 x.r := by rw [hr, hp3]; exact hlv2
    have hlo_p3 := A.lo_grows _ _ _ _ _ hg3 hlo2
    xrun hk
    all_goals try (xend; exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' rfl hkept, by xdrop hm⟩)
    have hb3 : b3 = true := by
      have h0 : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
      exact hr3.1 (by simpa using h0)
    subst hb3
    xcallHe hIn with (⟨x.S, x.B, x.d, p3.1, p3.2, x.lo, ⟨x.k, x.r⟩⟩ : AArgsR A RecK) (frame := F_p4)
    case hd => decide
    case hmem =>
      simp only [installCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h48, memRegion_zero]
      xnormt; xent
    case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [installCR, amCR, regsDR, RecOKR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨h14, h15, ⟨⟨hD, hk32, hkn, hshape, hat0, hrl_p3⟩, htag 1 rfl,
        installFresh_of_ccvR hm1 rfl (by rw [hp3, hp2]; exact henv1) (by rw [hp3, hp2]; exact hdec1)
          (fun c hc => by rw [hr] at hc; cases hc; rfl),
        by rw [hp3]; exact A.decD_grows (A.grows_trans hg1 hg2) (A.rl_dec hRL)⟩,
        hlo_p3, by simp only [calleeNeed]; lia⟩
    case hacc =>
      simp only [installCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨⟨hacc, hdacc⟩, hsa48⟩
    case hstk => simp only [Reg64s.get64, h48]; exact hstk48
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
    intro s_p4 _
    simp only [installCR, amCR]
    refine wpS_open2 (fun v_p4 p4 hp => ?_)
    obtain ⟨hmI, -, hgI⟩ := hp
    cases v_p4
    rw [hr] at hmI
    simp only [installCI] at hmI
    xrun hk
    xend
    refine kind_ret A (σ' := p4.1) (g' := p4.2) ?_ rfl hsaved hkept ?_ ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · rw [hr]; exact (kind_axiom A cv x.σ).trans (axM_ofred hqf hm1 hstd h56 (by rw [h59']; rfl) (by rw [← hp2]; exact hck) (by rw [← hp2, ← hp3]; exact hmI))
    · exact A.grows_trans hg1 (A.grows_trans hg2 (A.grows_trans hg3 hgI))
    · rw [← hsp]; exact ret_frame hm (by lia)
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' rfl hkept, by xdrop hm⟩
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' rfl hkept, by xdrop hm⟩
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' rfl hkept, by xdrop hm⟩
  ·
    have hb2 : b2 = false := by
      have h0 : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
      cases b2
      · rfl
      · exact absurd h0 (hr2.2 rfl)
    subst hb2
    have h56 : (BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.k + 1) 0#64) == hs2.getD 56 0#32) = false := by
      assumption
    have h59 : (BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.k + 1) 0#64) == hs2.getD 59 0#32) = false := by
      assumption
    have h60 : (BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.k + 1) 0#64) == hs2.getD 60 0#32) = false := by
      assumption
    have h46 : (BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.k + 1) 0#64) == hs2.getD 46 0#32) = false := by
      assumption
    have h47 : (BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.k + 1) 0#64) == hs2.getD 47 0#32) = false := by
      assumption
    have h24 : BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.k + 1) 0#64) = hs2.getD 24 0#32 := by assumption
    have h24' := beq_iff_eq.mpr h24
    rw [cq 56 .trustCompilerName rfl] at h56
    rw [cq 59 .ofReduceNatName rfl] at h59
    rw [cq 60 .ofReduceBoolName rfl] at h60
    rw [cq 46 .propextName rfl] at h46
    rw [cq 47 .choiceName rfl] at h47
    rw [cq 24 .sorryAxName rfl] at h24'
    xend
    refine kind_ret A (σ' := p2.1) (g' := p2.2) ?_ rfl hsaved hkept ?_ ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · rw [hr, hp2]
      exact (kind_axiom A cv x.σ).trans (axM_sorry hqf hm1 hstd h56 (by rw [h59, h60]; rfl) (by rw [h46, h47]; rfl)
        h24')
    · exact A.grows_trans hg1 hg2
    · rw [← hsp, ACellsR, DeclCells, hV2, rec_split x.d.db _ x.d.dw x.k (by lia) hk2 hea, ← h14]
      exact ret_frame hm (by lia)
  ·
    have hb2 : b2 = false := by
      have h0 : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
      cases b2
      · rfl
      · exact absurd h0 (hr2.2 rfl)
    subst hb2
    have h56 : (BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.k + 1) 0#64) == hs2.getD 56 0#32) = false := by
      assumption
    have h59 : (BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.k + 1) 0#64) == hs2.getD 59 0#32) = false := by
      assumption
    have h60 : BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.k + 1) 0#64) = hs2.getD 60 0#32 := by assumption
    have h60' := beq_iff_eq.mpr h60
    rw [cq 56 .trustCompilerName rfl] at h56
    rw [cq 59 .ofReduceNatName rfl] at h59
    rw [cq 60 .ofReduceBoolName rfl] at h60'
    xcallHe hO with (⟨x.S, x.B, x.d, p2.1, p2.2, x.lo,
        ⟨cv, x.d.bb + BitVec.ofNat 64 (8 * ((x.d.dw.getD (4 * x.k + 1) 0#64).toNat / 2 ^ 32))⟩⟩ :
        AArgsR A CvL) (frame := F3)
    case hd => decide
    case hmem =>
      simp only [ofRedCR, amCR, ACellsR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h48, memRegion_zero, DeclCells, hV2, rec_split x.d.db _ x.d.dw x.k (by lia) hk2 hea, ← h14]
      xnormt; xent
    case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [ofRedCR, amCR, regsNLTR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      refine ⟨h14, h15, ⟨?_, blk_L _ _, ?_, hLps, hlv2, hdn2⟩, hlo2, by simp only [calleeNeed]; lia⟩
      · rw [zx_lo]; exact hname
      · rw [zx_lo, ← hty]; exact Nat.mod_eq_of_lt (hty ▸ ht32)
    case hacc =>
      simp only [ofRedCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨⟨hacc, hdacc⟩, hsa48⟩
    case hstk => simp only [Reg64s.get64, h48]; exact hstk48
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
    intro s3 _
    simp only [ofRedCR, amCR]
    refine wpS_open2 (fun b3 p3 hp => ?_)
    obtain ⟨hm3, hr3, hg3⟩ := hp
    obtain ⟨hck, hp3⟩ := pureChk_ok hm3
    simp only [resZ, afterCall] at hr3
    simp only [fvxR] at hck
    rw [hfv p2.1 p2.2] at hck
    have hrl_p3 : RecLiveR A p3.1 x.r := by rw [hr, hp3]; exact hlv2
    have hlo_p3 := A.lo_grows _ _ _ _ _ hg3 hlo2
    xrun hk
    all_goals try (xend; exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' rfl hkept, by xdrop hm⟩)
    have hb3 : b3 = true := by
      have h0 : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
      exact hr3.1 (by simpa using h0)
    subst hb3
    xcallHe hIn with (⟨x.S, x.B, x.d, p3.1, p3.2, x.lo, ⟨x.k, x.r⟩⟩ : AArgsR A RecK) (frame := F_p4)
    case hd => decide
    case hmem =>
      simp only [installCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h48, memRegion_zero]
      xnormt; xent
    case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [installCR, amCR, regsDR, RecOKR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨h14, h15, ⟨⟨hD, hk32, hkn, hshape, hat0, hrl_p3⟩, htag 1 rfl,
        installFresh_of_ccvR hm1 rfl (by rw [hp3, hp2]; exact henv1) (by rw [hp3, hp2]; exact hdec1)
          (fun c hc => by rw [hr] at hc; cases hc; rfl),
        by rw [hp3]; exact A.decD_grows (A.grows_trans hg1 hg2) (A.rl_dec hRL)⟩,
        hlo_p3, by simp only [calleeNeed]; lia⟩
    case hacc =>
      simp only [installCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨⟨hacc, hdacc⟩, hsa48⟩
    case hstk => simp only [Reg64s.get64, h48]; exact hstk48
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
    intro s_p4 _
    simp only [installCR, amCR]
    refine wpS_open2 (fun v_p4 p4 hp => ?_)
    obtain ⟨hmI, -, hgI⟩ := hp
    cases v_p4
    rw [hr] at hmI
    simp only [installCI] at hmI
    xrun hk
    xend
    refine kind_ret A (σ' := p4.1) (g' := p4.2) ?_ rfl hsaved hkept ?_ ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · rw [hr]; exact (kind_axiom A cv x.σ).trans (axM_ofred hqf hm1 hstd h56 (by rw [h59, h60']; rfl) (by rw [← hp2]; exact hck) (by rw [← hp2, ← hp3]; exact hmI))
    · exact A.grows_trans hg1 (A.grows_trans hg2 (A.grows_trans hg3 hgI))
    · rw [← hsp]; exact ret_frame hm (by lia)

theorem checkAxiom_meets_code {k : Nat} (hk : XInfixAt code k) (hfv : AtDeclR A) (hkd : KeepsDeclR A)
    (hQ : (qaCR A).Meets 0 (Kraken.Labels.label! "quot_arm"))
    (hC : (ccvCR A).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hS : (stdAxCR A).Meets 0 (Kraken.Labels.label! "std_axiom_ok"))
    (hT : (trustCR A).Meets 0 (Kraken.Labels.label! "trust_compiler_ok"))
    (hO : (ofRedCR A).Meets 0 (Kraken.Labels.label! "of_reduce_ax_ok"))
    (hIn : (installCR A 1).Meets 0 (Kraken.Labels.label! "env_install_axiom")) :
    (armCR A 1).Meets 0 (Kraken.Labels.label! "check_axiom") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts A x R ra t).runs_label (fun | .entry => r_entry A hk hfv hkd hQ hC hS hT hO hIn x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal⟩ hmem

/-- **`check_axiom`, the pinned text**, placed anywhere. -/
theorem check_axiom_meets {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k) (hfv : AtDeclR A)
    (hkd : KeepsDeclR A)
    (hQ : (qaCR A).Meets 0 (Kraken.Labels.label! "quot_arm"))
    (hC : (ccvCR A).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hS : (stdAxCR A).Meets 0 (Kraken.Labels.label! "std_axiom_ok"))
    (hT : (trustCR A).Meets 0 (Kraken.Labels.label! "trust_compiler_ok"))
    (hO : (ofRedCR A).Meets 0 (Kraken.Labels.label! "of_reduce_ax_ok"))
    (hIn : (installCR A 1).Meets 0 (Kraken.Labels.label! "env_install_axiom")) :
    (armCR A 1).Meets 0 (Kraken.Labels.label! "check_axiom") :=
  let ⟨_, hk'⟩ := ConLecheX86.F2.Prove.F9.Arms.Code.fnAxiom_infix hk
  checkAxiom_meets_code A hk' hfv hkd hQ hC hS hT hO hIn

end ConLecheX86.F2.Prove.F9.Arms.CheckAxiom
