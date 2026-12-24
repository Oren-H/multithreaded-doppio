import ConLecheX86.F2.Prove.Lvl.SubstMC
import ConLecheX86.F2.Prove.Lvl.LeqExit
import ConLecheX86.F2.Prove.Lvl.LeqFacts
import ConLecheX86.F2.Prove.Lvl.LvlIntern
import ConLecheX86.F2.Prove.Lvl.LCall
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Facts2
import X86WP.Heap.LendContract
import X86WP.Heap.Words

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F5c (LPLists StackCells StackFit)
open ConLecheX86.F2.Prove.F5c (lvlSubstC SubstArgs)
open ConLecheX86.F2.Prove.Lvl.SubstM (lvlSubstMC OnePair)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)

namespace ConLecheX86.F2.Prove.Lvl.LvlC

open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode
  callEntry_rsp' callEntry_r14' callEntry_r15' callEntry_rdi callEntry_rsi callEntry_rdx callEntry_rcx rsp_split8)

variable [XHost]

/-! ## `lvl_subst` with the list word lent read-only -/

omit [XHost] in
theorem byc_noRO_w32S (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih => exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
theorem byc_noRO_w32H (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih => exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
theorem byc_noRO_store (B S : BitVec 64) (img : StoreImg2) : SepProp.NoRO (StoreCells2 B S img) := by
  unfold StoreCells2 HotCellsLam2 HotCellsPi2 HotCellsApp2
  repeat (first | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsToWords64 _ _ |
    exact byc_noRO_w32S _ _ | exact byc_noRO_w32H _ _ | exact SepProp.NoRO.pointsTo32 _ _ | refine SepProp.NoRO.sepConj ?_ ?_)

/-- What the caller keeps of `lvl_subst`'s post: the post without the lent list word. -/
def substKeep (V : Tables2) (x : SubstArgs V) (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ⌜substLWF2 x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LimitCell t.regs.r14.toBitVec x.lim ∗ StackCells x.lo t.regs.rsp.toBitVec)

/-- **`lvl_subst` with the caller's list word lent read-only**: pre `(xb ↦₆₄* xws) ∗ rest`, post the same word
read-write again beside `substKeep`. -/
def substOwnC (V : Tables2) : Contract (SubstArgs V) :=
  lendC (lvlSubstMC V) (fun x _ => x.L.xb ↦₆₄* x.L.xws)
    (fun x t => StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
      (x.L.ks.cells ∗ x.L.vs.cells) ∗ LimitCell t.regs.r14.toBitVec x.lim ∗ StackCells x.lo t.regs.rsp.toBitVec)
    (substKeep V)

theorem substOwn_meets {V : Tables2} {d : Nat} {f : Int64} (h : (lvlSubstMC V).Meets d f) :
    (substOwnC V).Meets d f := by
  refine meets_lend h _ (fun x _ => x.L.xb ↦₆₄ᵣ* x.L.xws) _ _
    (fun x t => Lends.pointsToWords64 _ _) (fun x t => ?_) (fun x t s => ?_) (fun x t s => ?_)
  · simp only [lvlSubstMC, lvlSubstC, LPLists.cells]
    xent
  · simp only [lvlSubstMC, lvlSubstC, substKeep, LPLists.cells]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    refine entails_trans (Q := (⌜_⌝ ∗ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
      V.cells t.regs.r14.toBitVec vi' ∗ LimitCell t.regs.r14.toBitVec x.lim ∗ StackCells x.lo t.regs.rsp.toBitVec)) ∗
      ((x.L.xb ↦₆₄ᵣ* x.L.xws) ∗ x.L.ks.cells ∗ x.L.vs.cells)) (by xent) ?_
    exact sepConj_mono (Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
      (entails_refl _)))) (entails_anyHeap _)
  · unfold substKeep LimitCell StackCells
    exact SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.sepConj (byc_noRO_store _ _ _)
        (SepProp.NoRO.sepConj (V.noro _ _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _)
          (SepProp.NoRO.memRegion _ _))))

/-- **THE CALL RULE OF `lvl_subst_m`** (`lvlSubstMC`: `lvlSubstC` at one name and one level, the list word lent read-only by the caller): the
callee's return slot from the top of the stack area; after the return the continuation gets `substLW`'s answer, the
grown image (`StoreStep2`) and the list word again. -/
theorem wpS_callSub {V : Tables2} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (lvlSubstMC V).Meets 0 f) (y : SubstArgs V)
    (hmem : P ⊢ (y.L.xb ↦₆₄* y.L.xws) ∗ LAt V s.regs.r15.toBitVec s.regs.r14.toBitVec y.img y.vi y.lim y.lo
      s.regs.rsp.toBitVec F)
    (hok : StoreImgOK2 y.st y.img) (hv : V.ok y.st y.img y.vi)
    (hL : ConLecheX86.F2.Prove.F5c.LPLists.OK y.L y.st y.img s.regs.rdx.toBitVec.toNat) (hR : y.L.Regs s.regs.rdx.toBitVec.toNat s)
    (hu : (y.st.decodeL s.regs.rcx.toBitVec.toNat).isSome)
    (hlo : y.lo.toNat + cSlack ≤ y.lim.toNat) (hneed : y.lo.toNat + 32 + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec y.img) (hvacc : V.acc s.regs.r14.toBitVec y.vi)
    (hLacc : y.L.acc) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img),
      substLWF2 y.st y.L.ksL y.L.vsL s.regs.rcx.toBitVec.toNat = some ((afterCall s s').regs.rax.toBitVec.toNat, st') →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → StoreStep2 y.st st' y.img img' →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies ((y.L.xb ↦₆₄* y.L.xws) ∗
          LAt V s.regs.r15.toBitVec s.regs.r14.toBitVec img' vi' y.lim y.lo s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s')
    (hks : y.L.ks.cells = emp) (hvs : y.L.vs.cells = emp) (hone : OnePair y.L) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := callEntry_rsp' s 0
  have h14 := callEntry_r14' s 0
  have h15 := callEntry_r15' s 0
  have hrdx := callEntry_rdx s 0
  have hrcx := callEntry_rcx s 0
  have hrdi := callEntry_rdi s 0
  have hrsi := callEntry_rsi s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit := rsp_split8 (lo := y.lo) (r := s.regs.rsp.toBitVec) (by lia)
  refine wpS_callR' htgt (substOwn_meets hc) (x := y) (F := F) (D := 8) (by lia) (by decide) ?_ hal hdf ?_ ?_ ?_
    ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (((y.L.xb ↦₆₄* y.L.xws) ∗ (StoreCells2 (callEntry s 0).noMem.regs.r15.toBitVec
        (callEntry s 0).noMem.regs.r14.toBitVec y.img ∗ V.cells (callEntry s 0).noMem.regs.r14.toBitVec y.vi ∗
        (y.L.ks.cells ∗ y.L.vs.cells) ∗ LimitCell (callEntry s 0).noMem.regs.r14.toBitVec y.lim ∗
        StackCells y.lo (callEntry s 0).noMem.regs.rsp.toBitVec)) ∗ F)
    simp only [LAt, LCells, LimitCell, StackCells]
    rw [hsplit, hsp, h14, h15, hks, hvs, sepConj_emp, emp_sepConj]
    xent
  · show (StoreImgOK2 y.st y.img ∧ V.ok y.st y.img y.vi ∧ ConLecheX86.F2.Prove.F5c.LPLists.OK y.L y.st y.img _ ∧ y.L.Regs _ _ ∧ _ ∧ _) ∧ _
    refine ⟨⟨hok, hv, ?_, ?_, ?_, ?_⟩, hone⟩
    · rw [hrdx]; exact hL
    · obtain ⟨h1, h2, h3⟩ := hR
      refine ⟨?_, ?_, ?_⟩
      · rw [hrdi, h15]; exact h1
      · rw [hrsi, h15]; exact h2
      · rw [hrdx]
    · rw [hrcx]; exact hu
    · refine ⟨?_, ?_⟩
      · exact hlo
      · rw [hsp, hsub]; lia
  · intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [substOwnC, lendC, substKeep, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨st', img', vi', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_left_comm (y.L.xb ↦₆₄* y.L.xws), sepConj_assoc (⌜_⌝), sepConj_pure_left_comm,
      pure_sepConj] at hh1
    obtain ⟨⟨hm, hok', hv', ha', hst'⟩, hh1⟩ := hh1
    rw [h14] at ha'
    rw [hrcx] at hm
    refine hret s' st' img' vi' hm hok' hv' ha' hst' mm ⟨hh, ?_, hh2⟩
    rw [hsp, h14, h15] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [LAt, LCells, LimitCell, StackCells, Reg64s.get64]
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · show StoreAcc2 (callEntry s 0).noMem.regs.r15.toBitVec (callEntry s 0).noMem.regs.r14.toBitVec y.img ∧
      V.acc (callEntry s 0).noMem.regs.r14.toBitVec y.vi ∧ y.L.acc ∧
      StackArea y.lo (callEntry s 0).noMem.regs.rsp.toBitVec
    rw [h14, h15, hsp]; exact ⟨hacc, hvacc, hLacc, harea⟩
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

end ConLecheX86.F2.Prove.Lvl.LvlC

/-! ## The model: `byCasesLH` from its steps -/

namespace ConLecheX86.F2.Prove.Lvl.Leq

open ConLecheX86.Hand.Prove.Lvl.LeqLlq (HasLlq)

open ConLecheX86.Link ConLecheX86.F2.Prove.Lvl.LeqModel ConLecheX86.F2.Prove.Lvl.LvlC
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode
  callEntry_rsp' callEntry_r14' callEntry_r15' callEntry_rdi callEntry_rsi callEntry_rdx callEntry_rcx rsp_split8)

variable [XHost]

omit [XHost] in
/-- A parameter node that decodes: its name decodes, below it. -/
theorem byc_param {st : Store} {q p : Handle} (hv : st.viewL? q = some (.param p)) (hd : (st.decodeL q).isSome) :
    ∃ P, st.decodeN p = some P ∧ p < q ∧ st.decodeL q = some (.param P) := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hd
  have hi := decodeL_inv hL
  cases L with
  | param P =>
    obtain ⟨nh, h1, h2, h3⟩ := hi
    rw [hv] at h1
    cases h1
    exact ⟨P, h3, h2, hL⟩
  | zero => rw [hv] at hi; cases hi
  | succ u => obtain ⟨a, h1, -⟩ := hi; rw [hv] at h1; cases h1
  | max u w => obtain ⟨a, b, h1, -⟩ := hi; rw [hv] at h1; cases h1
  | imax u w => obtain ⟨a, b, h1, -⟩ := hi; rw [hv] at h1; cases h1

omit [XHost] in
/-- `byCasesLH` when the first verdict is not `some true`: that verdict. -/
theorem byc_stop {f : Nat} {q p l r z h1 l0 h2 r0 : Handle} {d : Int} {σ σ2 σ3 σ4 : RState}
    {st1 st2 st3 : Store} {o : Option Bool}
    (hz : σ.store.intern2 (.l .zero) = some (z, st1))
    (h1s : substLWF2 st1 [p] [z] l = some (h1, st2))
    (h1r : simplifyLHF2 h1 { σ with store := st2 } = .ok (l0, σ2))
    (h2s : substLWF2 σ2.store [p] [z] r = some (h2, st3))
    (h2r : simplifyLHF2 h2 { σ2 with store := st3 } = .ok (r0, σ3))
    (hc : leqCoreLHF2 f l0 r0 d σ3 = .ok (o, σ4)) (hne : o ≠ some true) :
    byCasesLHF2 f q p l r d σ = .ok (o, σ4) := by
  rw [byCases_eq, rm_bind_ok (ConLecheX86.F2.Prove.Lvl.LvlC.internLH_ok hz)]
  try dsimp only
  rw [rm_bind_ok ((substSimp_ok (σ := { σ with store := st1 }) h1s).trans h1r)]
  try dsimp only
  rw [rm_bind_ok ((substSimp_ok (σ := σ2) h2s).trans h2r)]
  try dsimp only
  rw [rm_bind_ok hc]
  rcases o with _ | _ | _
  · rfl
  · rfl
  · exact absurd rfl hne

omit [XHost] in
/-- `byCasesLH` when the first verdict is `some true`: the second round's `leqCoreLH`. -/
theorem byc_go {f : Nat} {q p l r z h1 l0 h2 r0 sq h3 ls h4 rs : Handle} {d : Int}
    {σ σ2 σ3 σ4 σ6 σ7 : RState} {st1 st2 st3 st5 st6 st7 : Store}
    (hz : σ.store.intern2 (.l .zero) = some (z, st1))
    (h1s : substLWF2 st1 [p] [z] l = some (h1, st2))
    (h1r : simplifyLHF2 h1 { σ with store := st2 } = .ok (l0, σ2))
    (h2s : substLWF2 σ2.store [p] [z] r = some (h2, st3))
    (h2r : simplifyLHF2 h2 { σ2 with store := st3 } = .ok (r0, σ3))
    (hc : leqCoreLHF2 f l0 r0 d σ3 = .ok (some true, σ4))
    (hsq : σ4.store.intern2 (.l (.succ q)) = some (sq, st5))
    (h3s : substLWF2 st5 [p] [sq] l = some (h3, st6))
    (h3r : simplifyLHF2 h3 { σ4 with store := st6 } = .ok (ls, σ6))
    (h4s : substLWF2 σ6.store [p] [sq] r = some (h4, st7))
    (h4r : simplifyLHF2 h4 { σ6 with store := st7 } = .ok (rs, σ7)) :
    byCasesLHF2 f q p l r d σ = leqCoreLHF2 f ls rs d σ7 := by
  rw [byCases_eq, rm_bind_ok (ConLecheX86.F2.Prove.Lvl.LvlC.internLH_ok hz)]
  try dsimp only
  rw [rm_bind_ok ((substSimp_ok (σ := { σ with store := st1 }) h1s).trans h1r)]
  try dsimp only
  rw [rm_bind_ok ((substSimp_ok (σ := σ2) h2s).trans h2r)]
  try dsimp only
  rw [rm_bind_ok hc]
  try dsimp only
  rw [rm_bind_ok (ConLecheX86.F2.Prove.Lvl.LvlC.internLH_ok hsq)]
  try dsimp only
  rw [rm_bind_ok ((substSimp_ok (σ := { σ4 with store := st5 }) h3s).trans h3r)]
  try dsimp only
  rw [rm_bind_ok ((substSimp_ok (σ := σ6) h4s).trans h4r)]

/-! ## Memory: the 24 bytes of locals, the list word -/

omit [XHost] in
theorem byc_split24 {r : BitVec 64} (_hr : r.toNat + 24 ≤ 2 ^ 64) :
    memRegion r 24 = memRegion r 4 ∗ memRegion (r + 4#64) 4 ∗ memRegion (r + 8#64) 4 ∗
      memRegion (r + 12#64) 4 ∗ memRegion (r + 16#64) 4 ∗ memRegion (r + 20#64) 4 := by
  have e1 := memRegion_split r 4 20 (by lia)
  have e2 := memRegion_split (r + BitVec.ofNat 64 4) 4 16 (by lia)
  have e3 := memRegion_split (r + BitVec.ofNat 64 4 + BitVec.ofNat 64 4) 4 12 (by lia)
  have e4 := memRegion_split (r + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4) 4 8 (by lia)
  have e5 := memRegion_split (r + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 +
    BitVec.ofNat 64 4) 4 4 (by lia)
  rw [show (24 : Nat) = 4 + 20 from rfl, e1, show (20 : Nat) = 4 + 16 from rfl, e2,
    show (16 : Nat) = 4 + 12 from rfl, e3, show (12 : Nat) = 4 + 8 from rfl, e4,
    show (8 : Nat) = 4 + 4 from rfl, e5]
  have a1 : r + BitVec.ofNat 64 4 = r + 4#64 := rfl
  have a2 : r + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : r + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = r + 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : r + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = r + 16#64 := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a5 : r + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 +
    BitVec.ofNat 64 4 = r + 20#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a5, a4, a3, a2, a1]

/-- The list word of a call: the key `p` in the low half, the value `z` in the high half. -/
def bycW (p z : BitVec 32) : BitVec 64 := z ++ p

omit [XHost] in
theorem bycW_lo (p z : BitVec 32) : (bycW p z).extractLsb' 0 32 = p := by
  rw [bycW, BitVec.extractLsb'_append_eq_of_add_le (by lia), BitVec.extractLsb'_eq_self]

omit [XHost] in
theorem bycW_hi (p z : BitVec 32) : (bycW p z).extractLsb' 32 32 = z := by
  rw [bycW, BitVec.extractLsb'_append_eq_of_le (by lia), Nat.sub_self, BitVec.extractLsb'_eq_self]

omit [XHost] in
theorem bycW_cells (a : BitVec 64) (p z : BitVec 32) :
    ((a ↦₃₂ p) ∗ ((a + 4#64) ↦₃₂ z)) = (a ↦₆₄* [bycW p z]) := by
  rw [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, X86WP.Heap.pointsTo64_halves, bycW_lo, bycW_hi]

omit [XHost] in
theorem bycW_u32_0 (p z : BitVec 32) : ConLecheX86.Prove.F5c.u32Of [bycW p z] 0 = p.toNat := by
  have := p.isLt
  unfold ConLecheX86.Prove.F5c.u32Of
  rw [show (0 : Nat) / 2 = 0 from rfl, show (0 : Nat) % 2 = 0 from rfl, List.getD_cons_zero, bycW,
    BitVec.toNat_append_eq_mul_add]
  lia

omit [XHost] in
theorem bycW_u32_1 (p z : BitVec 32) : ConLecheX86.Prove.F5c.u32Of [bycW p z] 1 = z.toNat := by
  have := p.isLt; have := z.isLt
  unfold ConLecheX86.Prove.F5c.u32Of
  rw [show (1 : Nat) / 2 = 0 from rfl, show (1 : Nat) % 2 = 1 from rfl, List.getD_cons_zero, bycW,
    BitVec.toNat_append_eq_mul_add]
  lia

omit [XHost] in
/-- The locals at an exit, back as one region. -/
theorem byc_close {r W : BitVec 64} {c e : BitVec 32} (hr : r.toNat + 24 ≤ 2 ^ 64) :
    (r ↦₆₄* [W]) ∗ ((r + 8#64) ↦₃₂ c) ∗ memRegion (r + 12#64) 4 ∗ ((r + 16#64) ↦₃₂ e) ∗
      memRegion (r + 20#64) 4 ⊢ memRegion r 24 := by
  rw [byc_split24 hr, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, X86WP.Heap.pointsTo64_halves,
    sepConj_assoc]
  refine sepConj_mono (hent_leaf (hpick_region_of_pts32 hpick_one)) (sepConj_mono
    (hent_leaf (hpick_region_of_pts32 hpick_one)) (sepConj_mono (hent_leaf (hpick_region_of_pts32 hpick_one))
      (sepConj_mono (entails_refl _) (sepConj_mono (hent_leaf (hpick_region_of_pts32 hpick_one))
        (entails_refl _)))))

/-! ## Small helpers -/

omit [XHost] in
theorem byc_zext {r : BitVec 64} (h : r.toNat < 2 ^ 32) : BitVec.setWidth 64 (BitVec.setWidth 32 r) = r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  lia

/-! ## The lists of a call of `lvl_subst`: one key, one value, in the word at `rsp` -/

omit [XHost] in
theorem byc_lists_ok {st : Store} {img : StoreImg2} {r : BitVec 64} {pW zW : BitVec 32} {p z n : Nat}
    (hn : n = 1) (hp : pW.toNat = p) (hz : zW.toNat = z) (hzd : (st.decodeL z).isSome)
    (hr : r.toNat + 8 ≤ 2 ^ 64) :
    ConLecheX86.F2.Prove.F5c.LPLists.OK ⟨r, [bycW pW zW], .ext 0, .ext 1, [p], [z]⟩ st img n := by
  subst hn
  refine ⟨rfl, ⟨by simp, fun i hi => ?_⟩, ⟨by simp, fun i hi => ?_⟩, ?_, by simpa using hr⟩
  · obtain rfl : i = 0 := by lia
    rw [Nat.add_zero, bycW_u32_0, hp]; rfl
  · obtain rfl : i = 0 := by lia
    rw [Nat.add_zero, bycW_u32_1, hz]; rfl
  · intro v hv
    simp only [List.take, List.mem_cons, List.not_mem_nil, or_false] at hv
    rw [hv]; exact hzd

omit [XHost] in
theorem byc_regs {r : BitVec 64} {pW zW : BitVec 32} {p z : Nat} {t : MachineData}
    (hdi : t.regs.rdi.toBitVec = r) (hsi : t.regs.rsi.toBitVec = r + 4#64) :
    LPLists.Regs ⟨r, [bycW pW zW], .ext 0, .ext 1, [p], [z]⟩ t.regs.rdx.toBitVec.toNat t := by
  refine ⟨?_, ?_, rfl⟩
  · show t.regs.rdi.toBitVec = r + BitVec.ofNat 64 (4 * 0)
    rw [hdi]; simp
  · show t.regs.rsi.toBitVec = r + BitVec.ofNat 64 (4 * 1)
    rw [hsi]

/-! ## The verdict of the self-call, the locals at the exit -/

omit [XHost] in
theorem byc_ocode_eq {o : Option Bool} {w : BitVec 64} (hw : w.toNat = ocode o) (hb : BitVec.setWidth 32 w = 1#32) :
    o = some true := by
  have h := congrArg BitVec.toNat hb
  simp only [BitVec.toNat_setWidth, hw] at h
  rcases o with _ | _ | _ <;> simp [ocode] at h ⊢

omit [XHost] in
theorem byc_ocode_ne {o : Option Bool} {w : BitVec 64} (hw : w.toNat = ocode o)
    (hb : (BitVec.setWidth 32 w == 1#32) = false) : o ≠ some true := by
  rintro rfl
  have : BitVec.setWidth 32 w = 1#32 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, hw]; rfl
  simp [this] at hb

omit [XHost] in
/-- The memory of a cut from the locals in pieces (the list word, the cells at 8 and 16). -/
theorem byc_cm {V : Tables2} {x : LArgs V} {t : MachineData} {R : SepProp} {ra : Int64} {img : StoreImg2}
    {vi : V.Img} {r W : BitVec 64} {c e : BitVec 32} (hr : r.toNat + 24 ≤ 2 ^ 64) :
    ((r ↦₆₄* [W]) ∗ ((r + 8#64) ↦₃₂ c) ∗ memRegion (r + 12#64) 4 ∗ ((r + 16#64) ↦₃₂ e) ∗
        memRegion (r + 20#64) 4) ∗
      ((r + 88#64) ↦₆₄ ra.toBitVec) ∗ ((r + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((r + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((r + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ KM t r ∗
      (LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img vi x.lim ∗ memRegion x.lo (r.toNat - x.lo.toNat) ∗ R) ⊢
    CM x t R ra img vi r := by
  unfold CM
  refine entails_trans (sepConj_mono_left (byc_close hr)) ?_
  xent

/-! ## The region -/

set_option maxHeartbeats 4000000 in
theorem r_byc {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.byc σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, p, hq32, hvq, hdq, hM⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlim, hlimt, hsa, hrd, hwr, hke⟩ := hfr
  obtain ⟨hP, hacc⟩ := hst
  obtain ⟨hf1, hfn, hlb, hrb, hd63⟩ := hlp
  have hok := hP.imgOK
  have hvok := hP.tabs
  have hva := hP.tacc
  have hls := hP.ls
  rw [← h14, ← h15] at hacc
  rw [← h14] at hva
  obtain ⟨P, hpN, hpq, hqd⟩ := byc_param hvq hdq
  obtain ⟨hlenq, -, hfoq, -⟩ := lnodeI hok hvq
  replace hfoq : u64At img.us (s.regs.rdx.toBitVec.toNat + 2) = pack p 0 := hfoq
  have hrB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := hacc.2.1
  have hjq : s.regs.rdx.toBitVec.toNat + 2 < img.us.length := by lia
  have hcs : cSlack = 331776 := rfl
  have hp32 : @LT.lt Nat instLTNat p (2 ^ 32) := by
    have : @LT.lt Nat instLTNat p s.regs.rdx.toBitVec.toNat := hpq
    lia
  have hsN : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h1 := hsa.2.1
    have h2 := hlimt
    rw [hsp] at h1 h2 ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 ⊢
    lia
  have hr56 : s.regs.rsp.toBitVec.toNat + 88 < 2 ^ 64 := by have := t.regs.rsp.toBitVec.isLt; lia
  have hpW : (img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32).toNat = p :=
    ConLecheX86.Prove.Store.unit_nat (u64At_pack hfoq hp32 (by decide)).1 hp32
  have h64 := StackArea.below (n := 96) hsa (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h64
  simp only [CM, LCells, StoreCells2]
  rw [← h14, ← h15, byc_split24 (by lia)]
  xrun hk
  have hlo8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  refine wpS_callMk (F := ?F1) X86WP.tgt_label cs.mkZero ⟨σ.store, img, vi⟩ x.lim x.lo ?hmem hok hvok trivial hlo8
    hacc hva h64 hal hdf ?hret ?hend
  case hmem =>
    simp only [LAt, LCells, StoreCells2]
    xent
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
  case hret =>
    intro s1 st1 img1 vi1 hz1 hok1 hvok1 hva1 hg1 hfz1
    simp only [afterCall] at hz1 hfz1
    dsimp only at hva1 hg1
    simp only [LAt, LCells, StoreCells2, sepConj_assoc]
    xrun hk
    obtain ⟨-, hx1, hdz1⟩ := ConLecheX86.Link.mkLZero2_spec hok.wf hz1
    have hP1 := LPost.intern (v := .zero) hls hok trivial hz1 hok1 hvok1 hva1 hg1 hfz1
    have hz32 := decodeL_lt32 hok1 hdz1
    obtain ⟨lU, hlU⟩ := Option.isSome_iff_exists.mp hlb.2
    have hlU1 := decodeL_ext hx1 hlU
    have hpN1 := decodeN_ext hx1 hpN
    have hzW : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = s1.regs.rax.toBitVec.toNat := by
      simp only [BitVec.toNat_setWidth]; lia
    refine wpS_callSub (F := ?F2) X86WP.tgt_label cs.subst
      ⟨st1, img1, vi1, ⟨s.regs.rsp.toBitVec, [bycW (img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32) (BitVec.setWidth 32 s1.regs.rax.toBitVec)],
        .ext 0, .ext 1, [p], [s1.regs.rax.toBitVec.toNat]⟩, x.lim, x.lo⟩
      ?hmem hok1 hvok1 (byc_lists_ok rfl hpW hzW (by rw [hdz1]; rfl) (by lia)) (byc_regs rfl rfl) ?hu hlim
      ?hneed (LPost.acc hP1 hacc) hva1 ?hLacc h64 hal rfl ?hret ?hend rfl rfl ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩
    case hmem =>
      simp only [LAt, LCells, StoreCells2]
      rw [← bycW_cells]
      xent
    case hu =>
      show (st1.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat).isSome
      rw [byc_zext hlb.1, hlU1]; rfl
    case hneed => show x.lo.toNat + 32 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hLacc => exact ⟨RdOK.within hrd (by simp), trivial, trivial⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
    case hret =>
      intro s2 st2 img2 vi2 hs2 hok2 hvok2 hva2 hst2
      simp only [afterCall] at hs2
      dsimp only at hs2 hva2 hst2
      rw [byc_zext hlb.1] at hs2
      obtain ⟨hP2', hd2'⟩ := LPost.subst (σ := { σ with store := st1 }) hP1.ls hP1.imgOK hpN1 hdz1 hlU1 hs2 hok2
        hvok2 hva2 hst2
      have hh132 := decodeL_lt32 hok2 hd2'
      have hC2' := hP1.trans hP2'
      simp only [LAt, LCells, StoreCells2, sepConj_assoc]
      xrun hk
      refine wpS_callL (F := ?F3) X86WP.tgt_label cs.simp ⟨{ σ with store := st2 }, img2, vi2, x.lo, x.lim⟩ ?hmem
        hok2 hvok2 hP2'.ls hlim ?hneed ?hargs (LPost.acc hC2' hacc) hva2 h64 hal rfl ?hret ?hend
      case hmem =>
        simp only [LAt, LCells, StoreCells2]
        xent
      case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hargs =>
        show LArg { σ with store := st2 } (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))
        rw [byc_zext hh132]
        exact ⟨hh132, by rw [hd2']; rfl⟩
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
          ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
      case hret =>
        intro s3 σ2 img3 vi3 v3 hrun3 hres3 hpost3
        rw [callEntry_rdi] at hrun3 hres3
        simp only [afterCall] at hres3
        dsimp only at hrun3 hres3 hpost3
        obtain ⟨hrax3, l1, -, hdl0⟩ := hres3
        rw [byc_zext hh132] at hrun3
        subst hrax3
        have hl032 := decodeL_lt32 hpost3.imgOK hdl0
        have hC2 := hC2'.trans hpost3
        simp only [LAt, LCells, StoreCells2, sepConj_assoc]
        xrun hk
        obtain ⟨lV, hlV⟩ := Option.isSome_iff_exists.mp hrb.2
        have hlV2 := decodeL_ext hC2.ext hlV
        have hpN2 := decodeN_ext hC2.ext hpN
        have hdz2 := decodeL_ext (hP2'.ext.trans hpost3.ext) hdz1
        refine wpS_callSub (F := ?F4) X86WP.tgt_label cs.subst
          ⟨σ2.store, img3, vi3, ⟨s.regs.rsp.toBitVec, [bycW (img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32) (BitVec.setWidth 32 s1.regs.rax.toBitVec)], .ext 0, .ext 1, [p], [s1.regs.rax.toBitVec.toNat]⟩,
            x.lim, x.lo⟩
          ?hmem hpost3.imgOK hpost3.tabs (byc_lists_ok rfl hpW hzW (by rw [hdz2]; rfl) (by lia)) (byc_regs rfl rfl)
          ?hu hlim ?hneed (LPost.acc hC2 hacc) hpost3.tacc ?hLacc h64 hal rfl ?hret ?hend rfl rfl ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩
        case hmem =>
          simp only [LAt, LCells, StoreCells2]
          xent
        case hu =>
          show (σ2.store.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat).isSome
          rw [byc_zext hrb.1, hlV2]; rfl
        case hneed => show x.lo.toNat + 32 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hLacc => exact ⟨RdOK.within hrd (by simp), trivial, trivial⟩
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
        case hret =>
          intro s4 st4 img4 vi4 hs4 hok4 hvok4 hva4 hst4
          simp only [afterCall] at hs4
          dsimp only at hs4 hva4 hst4
          rw [byc_zext hrb.1] at hs4
          obtain ⟨hP3', hd3'⟩ := LPost.subst (σ := σ2) hpost3.ls hpost3.imgOK hpN2 hdz2 hlV2 hs4 hok4
            hvok4 hva4 hst4
          have hh232 := decodeL_lt32 hok4 hd3'
          have hC3' := hC2.trans hP3'
          simp only [LAt, LCells, StoreCells2, sepConj_assoc]
          xrun hk
          refine wpS_callL (F := ?F5) X86WP.tgt_label cs.simp ⟨{ σ2 with store := st4 }, img4, vi4, x.lo, x.lim⟩
            ?hmem hok4 hvok4 hP3'.ls hlim ?hneed ?hargs (LPost.acc hC3' hacc) hva4 h64 hal rfl ?hret ?hend
          case hmem =>
            simp only [LAt, LCells, StoreCells2]
            xent
          case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
          case hargs =>
            show LArg { σ2 with store := st4 } (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec))
            rw [byc_zext hh232]
            exact ⟨hh232, by rw [hd3']; rfl⟩
          case hend =>
            intro ra' a' s' hends hm'
            exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
              ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
          case hret =>
            intro s5 σ3 img5 vi5 v5 hrun5 hres5 hpost5
            rw [callEntry_rdi] at hrun5 hres5
            simp only [afterCall] at hres5
            dsimp only at hrun5 hres5 hpost5
            obtain ⟨hrax5, l2, -, hdr0⟩ := hres5
            rw [byc_zext hh232] at hrun5
            subst hrax5
            have hr032 := decodeL_lt32 hpost5.imgOK hdr0
            have hC3 := hC3'.trans hpost5
            simp only [LAt, LCells, StoreCells2, sepConj_assoc]
            xrun hk
            have hf32 : fuel0 t < 2 ^ 32 := Nat.mod_lt _ (by decide)
            have hr13 : s.regs.r13.toBitVec.toNat < 2 ^ 32 := by lia
            have hdl03 := decodeL_ext (hP3'.ext.trans hpost5.ext) hdl0
            refine wpS_callL (F := ?F6) X86WP.tgt_label hrec ⟨σ3, img5, vi5, x.lo, x.lim⟩ ?hmem hpost5.imgOK
              hpost5.tabs hpost5.ls hlim ?hneed ?hargs (LPost.acc hC3 hacc) hpost5.tacc h64 hal rfl ?hret ?hend
            case hmem =>
              simp only [LAt, LCells, StoreCells2]
              xent
            case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
            case hargs =>
              show (LArg σ3 (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)) ∧
                LArg σ3 (BitVec.setWidth 64 (BitVec.setWidth 32 s5.regs.rax.toBitVec)) ∧
                s.regs.r12.toBitVec.toInt.natAbs +
                  (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat % 2 ^ 32 < 2 ^ 63) ∧
                (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat % 2 ^ 32 < n
              rw [byc_zext hl032, byc_zext hr032, byc_zext hr13]
              exact ⟨⟨⟨hl032, by rw [hdl03]; rfl⟩, ⟨hr032, by rw [hdr0]; rfl⟩, by lia⟩, by lia⟩
            case hend =>
              intro ra' a' s' hends hm'
              exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
                ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
            case hret =>
              intro s6 σ4 img6 vi6 o hrun6 hres6 hpost6
              rw [callEntry_rdi, callEntry_rsi, callEntry_rdx, callEntry_rcx] at hrun6
              simp only [afterCall] at hres6
              dsimp only at hrun6 hres6 hpost6
              rw [byc_zext hl032, byc_zext hr032, byc_zext hr13, Nat.mod_eq_of_lt hr13] at hrun6
              have hC4 := hC3.trans hpost6
              simp only [LAt, LCells, StoreCells2, sepConj_assoc]
              have hM4 := fun hne => hM.trans (byc_stop (q := s.regs.rdx.toBitVec.toNat) hz1 hs2 hrun3 hs4 hrun5 hrun6 hne)
              have hC4t : LPost V t.regs.r14.toBitVec σ σ4 img img6 vi6 := by rw [← h14]; exact hC4
              have hacc4 : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img6 := by
                rw [← h14, ← h15]; exact LPost.acc hC4 hacc
              xrun hk stops ["lvl_leq_core__out"]
              case ht =>
                rename_i hjb
                intro m' hm'
                refine out_runs hk _ ⟨hsp, hal, h14, h15, rfl, hkept, hlim, hlimt, hsa, hrd, hwr, hke⟩
                  ⟨hP.trans hC4t, hacc4⟩ (hM4 (byc_ocode_ne hres6 hjb)) hres6 ?_
                refine SepProp.Satisfies.mono (entails_trans ?_ (byc_cm (W := bycW (img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32) (BitVec.setWidth 32 s1.regs.rax.toBitVec))
                  (r := s.regs.rsp.toBitVec) (c := BitVec.setWidth 32 s3.regs.rax.toBitVec) (e := BitVec.setWidth 32 s.regs.rdx.toBitVec)
                  (by lia))) hm'
                simp only [LCells, StoreCells2]
                rw [← h14, ← h15]
                xent
              rename_i hjb
              have ho := byc_ocode_eq hres6 hjb
              subst ho
              have hq4 := decodeL_ext hC4.ext hqd
              refine wpS_callMk (F := ?F7) X86WP.tgt_label cs.mkSucc ⟨σ4.store, img6, vi6⟩ x.lim x.lo ?hmem
                hpost6.imgOK hpost6.tabs ?hneed hlo8 (LPost.acc hC4 hacc) hpost6.tacc h64 hal rfl ?hret ?hend
              case hmem =>
                simp only [LAt, LCells, StoreCells2]
                xent
              case hneed =>
                show (σ4.store.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat).isSome
                rw [byc_zext hq32, hq4]; rfl
              case hend =>
                intro ra' a' s' hends hm'
                exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
                  ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
              case hret =>
                intro s7 st7 img7 vi7 hm7 hok7 hvok7 hva7 hg7 hf7
                rw [callEntry_rdi] at hm7
                simp only [afterCall] at hm7 hf7
                dsimp only at hm7 hva7 hg7 hf7
                rw [byc_zext hq32] at hm7
                obtain ⟨-, hx7, hdsq⟩ := ConLecheX86.Link.mkLSucc2_spec hpost6.imgOK.wf hq4 hm7
                have hP5 := LPost.intern (v := .succ s.regs.rdx.toBitVec.toNat) hpost6.ls hpost6.imgOK
                  (by show (σ4.store.decodeL _).isSome; rw [hq4]; rfl) hm7 hok7 hvok7 hva7 hg7 hf7
                have hsq32 := decodeL_lt32 hok7 hdsq
                have hC5 := hC4.trans hP5
                have hx47 : σ.store.Ext st7 := hC4.ext.trans hx7
                have hlU7 := decodeL_ext hx47 hlU
                have hpN7 := decodeN_ext hx47 hpN
                have hsqW : (BitVec.setWidth 32 s7.regs.rax.toBitVec).toNat = s7.regs.rax.toBitVec.toNat := by
                  simp only [BitVec.toNat_setWidth]; lia
                simp only [LAt, LCells, StoreCells2, sepConj_assoc]
                rw [← bycW_cells]
                simp only [sepConj_assoc]
                xrun hk
                refine wpS_callSub (F := ?F8) X86WP.tgt_label cs.subst
                  ⟨st7, img7, vi7, ⟨s.regs.rsp.toBitVec, [bycW (img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32) (BitVec.setWidth 32 s7.regs.rax.toBitVec)], .ext 0, .ext 1, [p],
                    [s7.regs.rax.toBitVec.toNat]⟩, x.lim, x.lo⟩
                  ?hmem hok7 hvok7 (byc_lists_ok rfl hpW hsqW (by rw [hdsq]; rfl) (by lia)) (byc_regs rfl rfl)
                  ?hu hlim ?hneed (LPost.acc hC5 hacc) hva7 ?hLacc h64 hal rfl ?hret ?hend rfl rfl ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩
                case hmem =>
                  simp only [LAt, LCells, StoreCells2]
                  rw [← bycW_cells]
                  xent
                case hu =>
                  show (st7.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat).isSome
                  rw [byc_zext hlb.1, hlU7]; rfl
                case hneed => show x.lo.toNat + 32 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
                case hLacc => exact ⟨RdOK.within hrd (by simp), trivial, trivial⟩
                case hend =>
                  intro ra' a' s' hends hm'
                  exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
                    ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
                case hret =>
                  intro s8 st8 img8 vi8 hs8 hok8 hvok8 hva8 hst8
                  simp only [afterCall] at hs8
                  dsimp only at hs8 hva8 hst8
                  rw [byc_zext hlb.1] at hs8
                  obtain ⟨hP6', hd6'⟩ := LPost.subst (σ := { σ4 with store := st7 }) hP5.ls hP5.imgOK hpN7 hdsq hlU7
                    hs8 hok8 hvok8 hva8 hst8
                  have hh332 := decodeL_lt32 hok8 hd6'
                  have hC6' := hC5.trans hP6'
                  simp only [LAt, LCells, StoreCells2, sepConj_assoc]
                  xrun hk
                  refine wpS_callL (F := ?F9) X86WP.tgt_label cs.simp ⟨{ σ4 with store := st8 }, img8, vi8, x.lo, x.lim⟩
                    ?hmem hok8 hvok8 hP6'.ls hlim ?hneed ?hargs (LPost.acc hC6' hacc) hva8 h64 hal rfl ?hret ?hend
                  case hmem =>
                    simp only [LAt, LCells, StoreCells2]
                    xent
                  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
                  case hargs =>
                    show LArg { σ4 with store := st8 } (BitVec.setWidth 64 (BitVec.setWidth 32 s8.regs.rax.toBitVec))
                    rw [byc_zext hh332]
                    exact ⟨hh332, by rw [hd6']; rfl⟩
                  case hend =>
                    intro ra' a' s' hends hm'
                    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
                      ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
                  case hret =>
                    intro s9 σ6 img9 vi9 v9 hrun9 hres9 hpost9
                    rw [callEntry_rdi] at hrun9 hres9
                    simp only [afterCall] at hres9
                    dsimp only at hrun9 hres9 hpost9
                    obtain ⟨hrax9, l3, -, hdls⟩ := hres9
                    rw [byc_zext hh332] at hrun9
                    subst hrax9
                    have hls32 := decodeL_lt32 hpost9.imgOK hdls
                    have hC6 := hC6'.trans hpost9
                    simp only [LAt, LCells, StoreCells2, sepConj_assoc]
                    xrun hk
                    have hlV6 := decodeL_ext hC6.ext hlV
                    have hpN6 := decodeN_ext hC6.ext hpN
                    have hdsq6 := decodeL_ext (hP6'.ext.trans hpost9.ext) hdsq
                    refine wpS_callSub (F := ?F10) X86WP.tgt_label cs.subst
                      ⟨σ6.store, img9, vi9, ⟨s.regs.rsp.toBitVec, [bycW (img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32) (BitVec.setWidth 32 s7.regs.rax.toBitVec)], .ext 0, .ext 1, [p],
                        [s7.regs.rax.toBitVec.toNat]⟩, x.lim, x.lo⟩
                      ?hmem hpost9.imgOK hpost9.tabs (byc_lists_ok rfl hpW hsqW (by rw [hdsq6]; rfl) (by lia))
                      (byc_regs rfl rfl) ?hu hlim ?hneed (LPost.acc hC6 hacc) hpost9.tacc ?hLacc h64 hal rfl
                      ?hret ?hend rfl rfl ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩
                    case hmem =>
                      simp only [LAt, LCells, StoreCells2]
                      xent
                    case hu =>
                      show (σ6.store.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat).isSome
                      rw [byc_zext hrb.1, hlV6]; rfl
                    case hneed => show x.lo.toNat + 32 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
                    case hLacc => exact ⟨RdOK.within hrd (by simp), trivial, trivial⟩
                    case hend =>
                      intro ra' a' s' hends hm'
                      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
                        ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
                    case hret =>
                      intro s10 st10 img10 vi10 hs10 hok10 hvok10 hva10 hst10
                      simp only [afterCall] at hs10
                      dsimp only at hs10 hva10 hst10
                      rw [byc_zext hrb.1] at hs10
                      obtain ⟨hP7', hd7'⟩ := LPost.subst (σ := σ6) hpost9.ls hpost9.imgOK hpN6 hdsq6 hlV6 hs10 hok10
                        hvok10 hva10 hst10
                      have hh432 := decodeL_lt32 hok10 hd7'
                      have hC7' := hC6.trans hP7'
                      simp only [LAt, LCells, StoreCells2, sepConj_assoc]
                      xrun hk
                      refine wpS_callL (F := ?F11) X86WP.tgt_label cs.simp
                        ⟨{ σ6 with store := st10 }, img10, vi10, x.lo, x.lim⟩
                        ?hmem hok10 hvok10 hP7'.ls hlim ?hneed ?hargs (LPost.acc hC7' hacc) hva10 h64 hal rfl ?hret ?hend
                      case hmem =>
                        simp only [LAt, LCells, StoreCells2]
                        xent
                      case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
                      case hargs =>
                        show LArg { σ6 with store := st10 } (BitVec.setWidth 64 (BitVec.setWidth 32 s10.regs.rax.toBitVec))
                        rw [byc_zext hh432]
                        exact ⟨hh432, by rw [hd7']; rfl⟩
                      case hend =>
                        intro ra' a' s' hends hm'
                        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
                          ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
                      case hret =>
                        intro s11 σ7 img11 vi11 v11 hrun11 hres11 hpost11
                        rw [callEntry_rdi] at hrun11 hres11
                        simp only [afterCall] at hres11
                        dsimp only at hrun11 hres11 hpost11
                        obtain ⟨hrax11, l4, -, hdrs⟩ := hres11
                        rw [byc_zext hh432] at hrun11
                        subst hrax11
                        have hrs32 := decodeL_lt32 hpost11.imgOK hdrs
                        have hC7 := hC7'.trans hpost11
                        simp only [LAt, LCells, StoreCells2, sepConj_assoc]
                        xrun hk
                        have hM7 := hM.trans (byc_go (q := s.regs.rdx.toBitVec.toNat) hz1 hs2 hrun3 hs4 hrun5 hrun6
                          hm7 hs8 hrun9 hs10 hrun11)
                        have hC7t : LPost V t.regs.r14.toBitVec σ σ7 img img11 vi11 := by rw [← h14]; exact hC7
                        have hacc7 : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img11 := by
                          rw [← h14, ← h15]; exact LPost.acc hC7 hacc
                        have hdls7 := decodeL_ext (hP7'.ext.trans hpost11.ext) hdls
                        xcut (.top σ7 img11 vi11)
                        · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlim, hlimt, hsa, hrd, hwr, hke⟩, ⟨hP.trans hC7t, hacc7⟩,
                            ?_, ?_⟩
                          · show s.regs.r13.toBitVec.toNat + 0 ≤ fuel0 t ∧ fuel0 t < n + 1 ∧
                              LArg σ7 (BitVec.setWidth 64 (BitVec.setWidth 32 s9.regs.rax.toBitVec)) ∧
                              LArg σ7 (BitVec.setWidth 64 (BitVec.setWidth 32 s11.regs.rax.toBitVec)) ∧
                              s.regs.r12.toBitVec.toInt.natAbs + s.regs.r13.toBitVec.toNat + 0 < 2 ^ 63
                            rw [byc_zext hls32, byc_zext hrs32]
                            exact ⟨by lia, hfn, ⟨hls32, by rw [hdls7]; rfl⟩, ⟨hrs32, by rw [hdrs]; rfl⟩, by lia⟩
                          · show M0 x t = leqCoreLHF2 s.regs.r13.toBitVec.toNat
                              (BitVec.setWidth 64 (BitVec.setWidth 32 s9.regs.rax.toBitVec)).toNat
                              (BitVec.setWidth 64 (BitVec.setWidth 32 s11.regs.rax.toBitVec)).toNat
                              s.regs.r12.toBitVec.toInt σ7
                            rw [byc_zext hls32, byc_zext hrs32]
                            exact hM7
                        · refine SepProp.Satisfies.mono (entails_trans ?_ (byc_cm (r := s.regs.rsp.toBitVec)
                            (W := bycW (img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32) (BitVec.setWidth 32 s7.regs.rax.toBitVec)) (c := BitVec.setWidth 32 s9.regs.rax.toBitVec)
                            (e := BitVec.setWidth 32 s.regs.rdx.toBitVec) (by lia))) hm
                          simp only [LCells, StoreCells2]
                          rw [← h14, ← h15]
                          xent
                        · show 8 * s.regs.r13.toBitVec.toNat < 8 * s.regs.r13.toBitVec.toNat + 1
                          lia

end ConLecheX86.F2.Prove.Lvl.Leq
