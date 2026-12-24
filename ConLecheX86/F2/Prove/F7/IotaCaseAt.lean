import ConLecheX86.F2.Prove.F7.IotaBCallees
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.Prove.Env.TableLemmas
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.IotaB.CaseAt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.IotaB

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def b0 : Program := ⸨prog|
iota_case_at:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  testq %rdi, %rdi
  jne iota_case_at__k
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdx, %rbx
  movq %rcx, %rbp
  movq %r8, %r12
  movl %esi, %edi
  callq env_find
  testq %rax, %rax
  je iota_case_at__true
  cmpb $4, 0(%rax)
  jne iota_case_at__true
  movl 12(%rax), %ecx
  movl (%rdx,%rcx,8), %ecx
  cmpq %rbp, %rcx
  jne iota_case_at__true
  movq %rax, %rdi
  movq %rdx, %rsi
  movq %rbx, %rdx
  movq %rbp, %rcx
  movq %r12, %r8
  callq former_never_zero
  xorl $1, %eax
  jmp iota_case_at__out⸩

def b1 : Program := ⸨prog|
iota_case_at__true:
    movl $1, %eax⸩

def b2 : Program := ⸨prog|
iota_case_at__out:
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def b3 : Program := ⸨prog|
iota_case_at__k:
    xorl %eax, %eax
    retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

/-! ## The model's steps -/

/-- The K answer: `false`, the state untouched. -/
theorem m_isK (fe : EnvV) (eg : Bool) (k : KnotH) (d : Nat) (induct : Handle) (us : List Handle) (σ : RState) :
    iotaCase3HF2 fe eg k d true induct us σ = .ok (false, σ) := rfl

/-- The lookup inside `ctorFamilyH` is a pure read of the state. -/
theorem m_find (fe : EnvV) (induct : Handle) (σ : RState) :
    Red.findC fe induct σ = .ok (fe.findV σ.store induct, σ) := rfl

/-- No record, or a record that is not an inductive: `ctorFamilyH` is `none`. -/
theorem m_fam_none {fe : EnvV} {induct : Handle} {σ : RState}
    (h : ∀ cvT caps, fe.findV σ.store induct ≠ some (.indInfo cvT caps)) :
    ctorFamilyH fe induct σ = .ok (none, σ) := by
  show (Red.findC fe induct >>= _) σ = _
  rw [RM.bind_ok (m_find fe induct σ)]
  cases hc : fe.findV σ.store induct with
  | none => rfl
  | some c =>
    cases c with
    | indInfo cvT caps => exact absurd hc (h cvT caps)
    | _ => rfl

/-- An inductive's record: `ctorFamilyH` is `some`. -/
theorem m_fam_some {fe : EnvV} {induct : Handle} {σ : RState} {cvT : CValH} {caps : IndCapsH}
    (h : fe.findV σ.store induct = some (.indInfo cvT caps)) :
    ctorFamilyH fe induct σ = .ok (some (cvT, caps), σ) := by
  show (Red.findC fe induct >>= _) σ = _
  rw [RM.bind_ok (m_find fe induct σ), h]
  rfl

/-- The whole answer when `ctorFamilyH` is `none`: `true`. -/
theorem m_none {fe : EnvV} {eg : Bool} {k : KnotH} {d : Nat} {induct : Handle} {us : List Handle} {σ : RState}
    (h : ∀ cvT caps, fe.findV σ.store induct ≠ some (.indInfo cvT caps)) :
    iotaCase3HF2 fe eg k d false induct us σ = .ok (true, σ) := by
  show (ctorFamilyH fe induct >>= _) σ = _
  rw [RM.bind_ok (m_fam_none h)]
  rfl

/-- A record of an inductive whose level-parameter count differs from the comparands': `true`. -/
theorem m_len_ne {fe : EnvV} {eg : Bool} {k : KnotH} {d : Nat} {induct : Handle} {us : List Handle} {σ : RState}
    {cvT : CValH} {caps : IndCapsH} (h : fe.findV σ.store induct = some (.indInfo cvT caps))
    (hlen : cvT.lps.length ≠ us.length) :
    iotaCase3HF2 fe eg k d false induct us σ = .ok (true, σ) := by
  show (ctorFamilyH fe induct >>= _) σ = _
  rw [RM.bind_ok (m_fam_some h)]
  simp only [if_neg (show ¬((cvT.lps.length == us.length) = true) by simpa using hlen)]
  rfl

/-- The counts agree: the answer is the negation of `former_never_zero`'s. -/
theorem m_fnz {fe : EnvV} {eg : Bool} {k : KnotH} {d : Nat} {induct : Handle} {us : List Handle} {σ σ' : RState}
    {cvT : CValH} {caps : IndCapsH} {b : Bool} (h : fe.findV σ.store induct = some (.indInfo cvT caps))
    (hlen : cvT.lps.length = us.length)
    (hf : formerNeverZeroHF2 fe eg k d cvT caps us σ = .ok (b, σ')) :
    iotaCase3HF2 fe eg k d false induct us σ = .ok (!b, σ') := by
  show (ctorFamilyH fe induct >>= _) σ = _
  rw [RM.bind_ok (m_fam_some h)]
  simp only [if_pos (show ((cvT.lps.length == us.length) = true) by simpa using hlen)]
  show (formerNeverZeroHF2 fe eg k d cvT caps us >>= _) σ = _
  rw [RM.bind_ok hf]
  rfl

/-! ## The CREC words the text reads -/

/-- The level-parameter list's word offset: the high half of the CREC's word `o + 1` (`CREC_LPS` = byte 12). -/
def lpsOff (ws : List (BitVec 64)) (o : Nat) : Nat := fld (ws.getD (o + 1) 0) 32 32

/-- **The count the text reads** (`movl (%rdx,%rcx,8), %ecx` at the list base) is the constant's level-parameter
count, and the list's word lies inside the area (`ListAt`, `CRecOK`). -/
theorem lps_count {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : CRecOK ws lim o c) :
    fld (ws.getD (lpsOff ws o) 0) 0 32 = c.cv.lps.length ∧ lpsOff ws o < lim := by
  obtain ⟨-, -, hl, -, -⟩ := h
  obtain ⟨hb, hcnt, -⟩ := hl
  refine ⟨hcnt, ?_⟩
  simp only [lpsOff, listWords] at hb ⊢
  lia

/-- **The kind byte 4 is an inductive's**. -/
theorem crec_ind {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : CRecOK ws lim o c)
    (hk : kindOf ws o = 4) : ∃ cvT caps, c = .indInfo cvT caps :=
  ckOf_eq_ind.1 (h.kind ▸ hk)

/-- **A kind byte other than 4 is not an inductive's.** -/
theorem crec_not_ind {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : CRecOK ws lim o c)
    (hk : kindOf ws o ≠ 4) : ∀ cvT caps, c ≠ .indInfo cvT caps := by
  intro cvT caps hc
  exact hk (h.kind.trans (by rw [hc]; rfl))

/-! ## The frame of three pushed words -/

/-- The stack area split below the frame of 24 bytes, top-relative. -/
theorem area_split24 {lo r : BitVec 64} (h : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 24) 24 ∗ memRegion lo ((r - 24#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 24) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

theorem sub24_toNat {r : BitVec 64} (h : 24 ≤ r.toNat) : (r - 24#64).toNat = r.toNat - 24 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- The memory at a return on a path that pushed nothing (the K answer): the 24 bytes were never taken out. -/
theorem ret_mem0 {m : DataMem} {r lo ra : BitVec 64} {L A B C D R : SepProp}
    (hm : m ⊨ (r ↦₆₄ ra) ∗ L ∗ (A ∗ B ∗ C ∗ D ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) :
    m ⊨ memRegion r 8 ∗ ((A ∗ (L ∗ B ∗ C) ∗ D ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) := by
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _)) ?_
  xent

/-- The stack area split below the callee's return cell (8 bytes), top-relative. -/
theorem area_split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 8) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- The stack area split below the callee's return cell and the three saved words (four cells, top-relative). -/
theorem frame4 {lo r : BitVec 64} (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 8#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
        memRegion lo ((r - 32#64).toNat - lo.toNat)))) := by
  have h24 : (r - 24#64).toNat = r.toNat - 24 := sub24_toNat (by lia)
  have e : r - 24#64 - 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [frame3 (by lia), area_split8 (lo := lo) (r := r - 24#64) (by lia), e]

/-- **The memory at a return on the path through `env_find`**: the callee's return cell and the three saved words
are given back to the stack area, and the post's parts stand in `KCells` / `KnotWords` order. -/
theorem ret_mem_find {m : DataMem} {r lo ra v1 v2 v3 : BitVec 64}
    {St T Ev Hs Kp Lm Fu Tw Xc R : SepProp} (h32 : lo.toNat + 32 ≤ r.toNat)
    (hm : m ⊨ (r ↦₆₄ ra) ∗ ((r - 8#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 24#64) ↦₆₄ v3) ∗
      memRegion (r - 32#64) 8 ∗ (St ∗ T ∗ Ev ∗ Hs ∗ Kp ∗ Lm ∗ Fu ∗ Tw ∗ Xc ∗
        memRegion lo ((r - 32#64).toNat - lo.toNat)) ∗ R) :
    m ⊨ memRegion r 8 ∗ (((St ∗ T ∗ Ev ∗ Hs ∗ Kp) ∗ (Lm ∗ Fu ∗ Tw) ∗ Xc ∗
      memRegion lo (r.toNat - lo.toNat)) ∗ R) := by
  rw [frame4 h32]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono
    (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _))))) ?_
  xent

/-- **The memory at a return on the path through `former_never_zero`**: the knot's own cells came back from the
callee as one block (`KAt`), the three saved words go back to the stack area. -/
theorem ret_mem_knot {m : DataMem} {r lo ra v1 v2 v3 : BitVec 64} {A Lm Fu Tw Xc R : SepProp}
    (h24 : lo.toNat + 24 ≤ r.toNat)
    (hm : m ⊨ (r ↦₆₄ ra) ∗ ((r - 8#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 24#64) ↦₆₄ v3) ∗
      (A ∗ (Lm ∗ Fu ∗ Tw) ∗ Xc ∗ memRegion lo ((r - 24#64).toNat - lo.toNat)) ∗ R) :
    m ⊨ memRegion r 8 ∗ ((A ∗ (Lm ∗ Fu ∗ Tw) ∗ Xc ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) := by
  rw [frame3 h24]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono
    (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _))))) ?_
  xent

/-- A found constant's type is live. -/
theorem liveE_of_decodeE {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Store.live_of_decodeE hd
  simp only [LiveE, Store.viewE?, hv]
  rfl

/-- A CREC word index from a scaled register, under the no-wrap bound alone. -/
theorem idx_o' {o : Nat} (h : 8 * o < 2 ^ 64) : (BitVec.ofNat 64 o * 8#64).toNat / 8 = o := by
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  lia

theorem ofNat_toNat64 {o : Nat} (h : o < 2 ^ 64) : (BitVec.ofNat 64 o).toNat = o := by
  rw [BitVec.toNat_ofNat]
  lia

/-- The handles of a buffer's cells, cell by cell. -/
theorem getD_hs {vs : List (BitVec 32)} {i : Nat} (hi : i < vs.length) :
    (IotaB.hs vs).getD i 0 = (vs.getD i 0).toNat := by
  simp only [IotaB.hs, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

/-- `xorl $1, %eax` on an answer byte: the negation. -/
theorem xor1 {w : BitVec 64} {b : Bool} (h : w.toNat = b.toNat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w ^^^ 1#32)).toNat = (!b).toNat := by
  cases b with
  | false =>
    have e : w = 0#64 := by apply BitVec.eq_of_toNat_eq; rw [h]; rfl
    subst e; rfl
  | true =>
    have e : w = 1#64 := by apply BitVec.eq_of_toNat_eq; rw [h]; rfl
    subst e; rfl

/-! ## The bridge: a call to `env_find` from a region of a knot-form function -/

section Find

variable (W : KView) [XHost]

/-- The parts of `KAt` that `env_find` does not take: `T`'s cells, the H area, the kept tables, the two other
knot words, the callee's buffer, the stack area below the return cell, the caller's frame. -/
def FindRest (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CaseD) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (xc : SepProp)
    (r : BitVec 64) (F : SepProp) : SepProp :=
  (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells y.S x.tv ∗ (ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs) ∗
    (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptCells y.S y.B x.kept ∗ LimitCell y.S y.lim ∗ TowerCell y.S y.e ∗ xc ∗
    memRegion y.lo ((r - 8#64).toNat - y.lo.toNat) ∗ F

theorem wpS_callFindK {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 f) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CaseD) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ nm : Nat)
    (xc : SepProp)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      ((StoreCells2 y.B y.S x.img ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B x.env ∗ ConLecheX86.Prove.F7.FuelCell y.S φ) ∗
        FindRest W y x xc s.regs.rsp.toBitVec F))
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hdi : s.regs.rdi.toBitVec.toNat = nm) (hname : IsName y.σ.store nm)
    (hrep : StoreImgOK2 y.σ.store x.img ∧ EnvRep y.σ.store y.fe x.img x.env) (hφ : φ < 2 ^ 64)
    (hacc : StoreAcc2 y.B y.S x.img ∧ EnvAcc x.env)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (φ' : Nat), φ' ≤ φ →
      (match y.fe.findV y.σ.store nm with
        | none => (afterCall s s').regs.rax.toBitVec = 0#64 ∧ (afterCall s s').regs.rdx.toBitVec = 0#64
        | some c => CRecAt x.env c (afterCall s s').regs.rax.toBitVec (afterCall s s').regs.rdx.toBitVec) →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          ((StoreCells2 y.B y.S x.img ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B x.env ∗ ConLecheX86.Prove.F7.FuelCell y.S φ') ∗
            FindRest W y x xc s.regs.rsp.toBitVec F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ FindRest W y x xc s.regs.rsp.toBitVec F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  obtain ⟨t, ht⟩ : ∃ t : MachineData, (callEntry s 0).noMem = t := ⟨_, rfl⟩
  have e14 : t.regs.r14.toBitVec = y.S := by rw [← ht, callEntry_r14]; exact h14
  have e15 : t.regs.r15.toBitVec = y.B := by rw [← ht, callEntry_r15]; exact h15
  have erdi : t.regs.rdi.toBitVec = s.regs.rdi.toBitVec := by
    rw [← ht]; simp [callEntry, Reg64s.get64, Reg64s.set64]
  refine wpS_callR' htgt hc
    (x := ({ st := y.σ.store, V := y.fe, img := x.img, e := x.env, n := nm, f := φ } : ConLecheX86.F2.Prove.Env.FindArgs))
    (F := FindRest W y x xc s.regs.rsp.toBitVec F) (D := 8) (by lia) (by lia) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    rw [ht]
    simp only [ConLecheX86.F2.Prove.Env.envFindC, e14, e15, ConLecheX86.F2.Prove.F7.KView.withEnv_envCells, Reg64s.get64,
      ConLecheX86.Prove.Env.FuelCell, ConLecheX86.Prove.F7.FuelCell]
    exact SepProp.entails_refl _
  · rw [ht]
    exact ⟨⟨hrep.1, hrep.2, hname, by rw [erdi]; exact hdi⟩, hφ⟩
  · intro s' hres
    rw [ht] at hres ⊢
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [ConLecheX86.F2.Prove.Env.envFindC, e14, e15, ConLecheX86.Prove.Env.FuelCell,
      sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨f', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨hle, hh1⟩ := hh1
    refine hret s' f' hle hres.1 mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [ConLecheX86.Prove.F7.FuelCell, Reg64s.get64]
    exact SepProp.entails_refl _
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · rw [ht]
    refine ⟨?_, hacc.2⟩
    rw [e14, e15]
    exact hacc.1
  · show StackAt 0 (s.regs.get64 .rsp - 8)
    simp only [Reg64s.get64]
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

end Find

/-! ## The region: one cut (the entry), six ends -/

section Region

variable (W : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

/-- The only cut: the entry (`iota_case_at` has no loop). -/
inductive Cut where
  | entry

def cuts (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CaseD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts Cut where
  lab | .entry => "iota_case_at"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (iotaCaseAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).args y s ∧
        (iotaCaseAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).acc y s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          ((iotaCaseAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).pre y t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (hX : ULExtraOK W)
    (hf : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hfnz : (formerNeverZeroC W K n).Meets 0 (Kraken.Labels.label! "former_never_zero"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CaseD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n y R ra t).Region ((iotaCaseAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨⟨hdi, hsi, hdx, hcx, hname, hbuf⟩, hr8D⟩, hrep, hn, htop, hlo, -⟩,
    ⟨hacc, hxacc, harea⟩, hrs⟩ := hpre
  refine Whnf.wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
    (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗ ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ TowerCell y.S y.e ∗
      BufCells y.a.buf y.a.vs ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) ?_ ?_
  · simp only [iotaCaseAtK, rmC, caseSigD, KnotWords, LimitCell, h14]
    xent
  have hS : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hacc.1.1
  xstep 3
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hdf hkept (Whnf.end_any hm (by xent))
  rename_i hg
  have hg' : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by simpa [BitVec.ult] using hg
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  xrun hk
  ·
    rename_i haf0 hz0
    have hisKf : y.a.isK = false := by
      have h0 : y.a.isK.toNat = 0 := by rw [← hdi]; simp [hz0]
      cases hb : y.a.isK with
      | false => rfl
      | true => rw [hb] at h0; exact absurd h0 (by decide)
    have hdec : ∀ v ∈ hs y.a.vs, (y.σ.store.decodeL v).isSome := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.1 (hbuf.2.2.2 w hw)
      exact ConLecheX86.Link.decodeL_isSome_of_view hrep.1.wf hnd
    have hlo' : y.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
    obtain ⟨hsr, hsw⟩ : StackAt 24 s.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo; lia)
    refine Whnf.wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗
      (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗ ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ TowerCell y.S y.e ∗
        BufCells y.a.buf y.a.vs ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat)) ∗ R) ?_ ?_
    · rw [hrt, area_split24 (r := s.regs.rsp.toBitVec) hlo']
      xent
    xrun hk
    obtain ⟨vn, hvn⟩ := id hname
    have hi32 : y.a.induct < 2 ^ 32 := by
      have h1 : y.a.induct + 5 < y.x.img.us.length := ConLecheX86.F2.Prove.Env.name_word_lt hrep.1 hvn
      have h2 : y.x.img.us.length ≤ 2 ^ 32 := hrep.1.arena.len ▸ hrep.1.wf2.cap_le
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ 5) h1) h2
    have hlo32 : y.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
    have hsub24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := s.regs.rsp.toBitVec.isLt
      lia
    have e32 : s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    obtain ⟨Fr, hFr⟩ : ∃ Fr : SepProp, Fr = (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ R := ⟨_, rfl⟩
    refine wpS_callFindK W (by xtgt) hf y y.x y.φ y.a.induct (BufCells y.a.buf y.a.vs) (F := Fr)
      ?_ h14 h15 (Whnf.zext32 hsi hi32) hname ⟨hrep.1, hrep.2.2.1.1⟩
      (by unfold fuelTop at htop; lia) ⟨hacc.1, hacc.2.2.1⟩ ?_ ?_ hdf ?_ ?_
    ·
      subst hFr
      rw [area_split8 (r := s.regs.rsp.toBitVec - 24#64) (by rw [hsub24]; lia)]
      simp only [KCells, FindRest, caseSigD_xcells, KnotWords, LimitCell, h14]
      xent
    ·
      show StackArea y.lo (s.regs.rsp.toBitVec - 24#64 - 8#64)
      rw [e32]
      exact harea.below (by lia)
    ·
      show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
      rw [hsub24]
      lia
    ·
      intro s' φ' hφ' hres
      obtain ⟨ev, hev⟩ : ∃ ev : EnvImg, y.x.env = ev := ⟨y.x.env, rfl⟩
      have hEv : (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = EnvCells y.S ev := by
        subst hev; rfl
      subst hFr
      refine Whnf.wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
        (StoreCells2 y.B y.S y.x.img ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells y.S y.x.tv ∗ EnvCells y.S ev ∗
          (ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs) ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptCells y.S y.B y.x.kept ∗
          LimitCell y.S y.lim ∗ ConLecheX86.Prove.F7.FuelCell y.S φ' ∗ TowerCell y.S y.e ∗
          BufCells y.a.buf y.a.vs ∗
          memRegion y.lo ((s.regs.rsp.toBitVec - 32#64).toNat - y.lo.toNat)) ∗ R) ?_ ?_
      · rw [hEv]
        simp only [FindRest, ConLecheX86.Prove.Env.FuelCell, ConLecheX86.Prove.F7.FuelCell]
        rw [e32]
        xent
      xrun hk
      ·
        rename_i haf hnz
        have hraxne : s'.regs.rax.toBitVec ≠ 0#64 := by simpa using hnz
        obtain ⟨c, hc⟩ : ∃ c, y.fe.findV y.σ.store y.a.induct = some c := by
          cases hcc : y.fe.findV y.σ.store y.a.induct with
          | none => simp only [hcc] at hres; exact absurd hres.1 hraxne
          | some c => exact ⟨c, rfl⟩
        simp only [hc] at hres
        rw [hev] at hres
        have her : EnvRep y.σ.store y.fe y.x.img ev := by rw [← hev]; exact hrep.2.2.1.1
        obtain ⟨hwE0, hwE1, hwE2, hwE3⟩ : EnvAcc ev := by rw [← hev]; exact hacc.2.2.1
        simp only [EnvCells]
        obtain ⟨o, hcase⟩ := hres
        rcases hcase with ⟨hraxv, hrdxv, hok⟩ | ⟨hraxv, hrdxv, hok⟩
        ·
          have hb : o + 6 ≤ ev.ews.length := Nat.le_trans hok.1 her.et_le
          obtain ⟨hgeom1, hgeom2⟩ := her.eb_geom
          have hoN : (BitVec.ofNat 64 o).toNat = o := ofNat_toNat64 (by lia)
          have h8o : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o := by rw [BitVec.toNat_ofNat]; lia
          obtain ⟨hcnt, hlps⟩ := lps_count hok
          have hlps' : lpsOff ev.ews o < ev.ews.length := Nat.lt_of_lt_of_le hlps her.et_le
          have hraxI : s'.regs.rax = (⟨ev.eb + BitVec.ofNat 64 o * 8#64⟩ : UInt64) := by
            rw [TblWord.mul8]
            exact congrArg (fun w : BitVec 64 => (⟨w⟩ : UInt64)) hraxv
          have hrdxI : s'.regs.rdx = (⟨ev.eb⟩ : UInt64) :=
            congrArg (fun w : BitVec 64 => (⟨w⟩ : UInt64)) hrdxv
          rw [hraxI, hrdxI]
          xrun hk
          ·
            rw [hoN]
            have hlpsN : (BitVec.ofNat 64 (lpsOff ev.ews o)).toNat = lpsOff ev.ews o :=
              ofNat_toNat64 (by lia)
            have hval : BitVec.setWidth 64 (BitVec.setWidth 32 (ev.ews.getD (o + 1) 0#64 >>> 32)) =
                BitVec.ofNat 64 (lpsOff ev.ews o) := by
              apply BitVec.eq_of_toNat_eq
              rw [hlpsN]
              exact TblWord.sw_hi _
            rw [hval]
            xrun hk
            ·
              rename_i hk4 hcmp
              have hkind : kindOf ev.ews o = 4 := by
                rw [idx_o' (by lia : 8 * o < 2 ^ 64)] at hk4
                exact TblWord.sw8_eq hk4
              obtain ⟨cvT, caps, rfl⟩ := crec_ind hok hkind
              have hlen : cvT.lps.length = (hs y.a.vs).length := by
                rw [idx_o' (by lia : 8 * lpsOff ev.ews o < 2 ^ 64)] at hcmp
                have h1 : BitVec.setWidth 64 (BitVec.setWidth 32 (ev.ews.getD (lpsOff ev.ews o) 0#64)) =
                    s.regs.rcx.toBitVec := by simpa using hcmp
                have hcnt' : fld (ev.ews.getD (lpsOff ev.ews o) 0#64) 0 32 = cvT.lps.length := hcnt
                have h2 := congrArg BitVec.toNat h1
                rw [TblWord.sw_low, hcnt', hcx] at h2
                simpa [hs] using h2
              refine wpS_callKX (ConLecheX86.F2.Prove.F7.KView.withEnv W)
                (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
                  ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
                  ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
                  ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ R)
                (by xtgt) hfnz
                { S := y.S, B := y.B, fe := y.fe, x := y.x, σ := y.σ, φ := φ', e := y.e, lo := y.lo,
                  lim := y.lim,
                  a := { C := ev.eb + BitVec.ofNat 64 o * 8#64, base := ev.eb,
                         vs := KLoc.buf y.a.buf y.a.vs, usL := hs y.a.vs, cvT := cvT, caps := caps, D := y.a.D } }
                ?_ h14 h15 ?_ ?_ hrep (Nat.le_trans hφ' hn) (Nat.le_trans hφ' htop) hlo ?_ hacc hxacc ?_ ?_
                (by simp [hdf]) ?_ ?_
              ·
                simp only [KAt, KCells, KnotWords, ConLecheX86.F2.Prove.F7.FNZB.xcells, KLoc.cells, BufCells]
                rw [hEv]
                simp only [EnvCells]
                rw [area_split8 (lo := y.lo) (r := s.regs.rsp.toBitVec - 24#64) (by rw [hsub24]; lia), e32]
                xent
              ·
                refine ⟨?_, ?_, ?_, ?_, hdec, ?_, ?_⟩
                · simp [callEntry, Reg64s.get64, Reg64s.set64]
                · simp [callEntry, Reg64s.get64, Reg64s.set64]
                · show (callEntry _ 0).noMem.regs.rdx.toBitVec = y.a.buf
                  rw [show (callEntry _ 0).noMem.regs.rdx = s.regs.rdx from by
                    simp [callEntry, Reg64s.get64, Reg64s.set64]]
                  exact hdx
                · show (callEntry _ 0).noMem.regs.rcx.toBitVec.toNat = (hs y.a.vs).length
                  rw [show (callEntry _ 0).noMem.regs.rcx = s.regs.rcx from by
                    simp [callEntry, Reg64s.get64, Reg64s.set64]]
                  simpa [hs] using hcx
                · exact liveE_of_decodeE ((hX _ _ _ _ hrep.2.2.1).2 _ _ hc)
                · show (callEntry _ 0).noMem.regs.r8.toBitVec = y.a.D
                  rw [show (callEntry _ 0).noMem.regs.r8 = s.regs.r8 from by
                    simp [callEntry, Reg64s.get64, Reg64s.set64]]
                  exact hr8D
              ·
                refine ⟨?_, ?_, Nat.le_of_lt hbuf.2.1, ?_⟩
                · rw [hev]
                  exact ⟨o, Or.inl ⟨by rw [TblWord.mul8], rfl, hok⟩⟩
                · simp [hs]
                · intro i hi
                  rw [getD_hs (by simpa [hs] using hi)]
              ·
                show y.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat
                rw [hsub24]
                lia
              ·
                rw [e32]
                exact harea.below (by lia)
              ·
                show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
                rw [hsub24]
                lia
              ·
                intro s'' v σ'' x'' φ'' hmodel hres' hrep' hgeom' hext' hφ'' hext'_pk
                refine Whnf.wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
                  ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
                  ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
                  ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
                  (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x'' ∗
                    (LimitCell y.S y.lim ∗ ConLecheX86.Prove.F7.FuelCell y.S φ'' ∗ TowerCell y.S y.e) ∗
                    BufCells y.a.buf y.a.vs ∗
                    memRegion y.lo ((s.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat)) ∗ R) ?_ ?_
                · simp only [KAt, KnotWords, ConLecheX86.F2.Prove.F7.FNZB.xcells, KLoc.cells, BufCells]
                  xent
                xrun hk
                xend
                refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) (!v) σ'' x'' φ'' ?_ (by simp [hdf]) hsaved hkept
                  ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
                · rw [hrt]
                  try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                · show iotaCase3HF2 y.fe y.e (K y.fe n y.e) y.a.D.toNat y.a.isK y.a.induct (hs y.a.vs) y.σ = _
                  rw [hisKf]
                  exact m_fnz hc hlen hmodel
                · exact xor1 hres'
                · exact hrep'
                · exact hgeom'
                · exact hext'
                · exact ⟨Nat.le_trans hφ'' hφ', hext'_pk⟩
                · rw [hrt]
                  simp only [KCells, KnotWords, caseSigD_xcells, BufCells]
                  exact ret_mem_knot (by lia) hm
              ·
                intro raa a' s'' hgu hmm
                exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hgu
                  hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (Whnf.end_any hmm (by xent))))
            ·
              rename_i hk4 hcmp
              have hkind : kindOf ev.ews o = 4 := by
                rw [idx_o' (by lia : 8 * o < 2 ^ 64)] at hk4
                exact TblWord.sw8_eq hk4
              obtain ⟨cvT, caps, rfl⟩ := crec_ind hok hkind
              have hcnt' : fld (ev.ews.getD (lpsOff ev.ews o) 0#64) 0 32 = cvT.lps.length := hcnt
              have hlen : cvT.lps.length ≠ (hs y.a.vs).length := by
                rw [idx_o' (by lia : 8 * lpsOff ev.ews o < 2 ^ 64)] at hcmp
                intro he
                refine absurd ?_ (by simpa using hcmp :
                  ¬(BitVec.setWidth 64 (BitVec.setWidth 32 (ev.ews.getD (lpsOff ev.ews o) 0#64)) =
                    s.regs.rcx.toBitVec))
                apply BitVec.eq_of_toNat_eq
                rw [TblWord.sw_low, hcnt', hcx, he]
                simp [hs]
              xend
              refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) true y.σ y.x φ' ?_ (by simp [hdf]) hsaved hkept
                ⟨?_, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ', fun _ _ _ => rfl⟩ ?_
              · rw [hrt]
                try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
              · show iotaCase3HF2 y.fe y.e (K y.fe n y.e) y.a.D.toNat y.a.isK y.a.induct (hs y.a.vs) y.σ = _
                rw [hisKf]
                exact m_len_ne hc hlen
              · rw [hrt]
                simp only [KCells, KnotWords, caseSigD_xcells]
                rw [hEv]
                simp only [EnvCells]
                exact ret_mem_find (by lia) hm
          ·
            rename_i hk4
            have hkind : kindOf ev.ews o ≠ 4 := by
              rw [idx_o' (by lia : 8 * o < 2 ^ 64)] at hk4
              exact TblWord.sw8_ne hk4
            have hnone : ∀ cvT caps, y.fe.findV y.σ.store y.a.induct ≠ some (.indInfo cvT caps) := by
              intro cvT caps hcc
              rw [hc] at hcc
              exact crec_not_ind hok hkind cvT caps (Option.some.inj hcc)
            xend
            refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) true y.σ y.x φ' ?_ (by simp [hdf]) hsaved hkept
              ⟨?_, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ', fun _ _ _ => rfl⟩ ?_
            · rw [hrt]
              try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            · show iotaCase3HF2 y.fe y.e (K y.fe n y.e) y.a.D.toNat y.a.isK y.a.induct (hs y.a.vs) y.σ = _
              rw [hisKf]
              exact m_none hnone
            · rw [hrt]
              simp only [KCells, KnotWords, caseSigD_xcells]
              rw [hEv]
              simp only [EnvCells]
              exact ret_mem_find (by lia) hm
        ·
          have hb : o + 6 ≤ ev.rws.length := Nat.le_trans hok.1 her.rt_le
          obtain ⟨hgeom1, hgeom2⟩ := her.rb_geom
          have hoN : (BitVec.ofNat 64 o).toNat = o := ofNat_toNat64 (by lia)
          have h8o : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o := by rw [BitVec.toNat_ofNat]; lia
          obtain ⟨hcnt, hlps⟩ := lps_count hok
          have hlps' : lpsOff ev.rws o < ev.rws.length := Nat.lt_of_lt_of_le hlps her.rt_le
          have hraxI : s'.regs.rax = (⟨ev.rb + BitVec.ofNat 64 o * 8#64⟩ : UInt64) := by
            rw [TblWord.mul8]
            exact congrArg (fun w : BitVec 64 => (⟨w⟩ : UInt64)) hraxv
          have hrdxI : s'.regs.rdx = (⟨ev.rb⟩ : UInt64) :=
            congrArg (fun w : BitVec 64 => (⟨w⟩ : UInt64)) hrdxv
          rw [hraxI, hrdxI]
          xrun hk
          ·
            rw [hoN]
            have hlpsN : (BitVec.ofNat 64 (lpsOff ev.rws o)).toNat = lpsOff ev.rws o :=
              ofNat_toNat64 (by lia)
            have hval : BitVec.setWidth 64 (BitVec.setWidth 32 (ev.rws.getD (o + 1) 0#64 >>> 32)) =
                BitVec.ofNat 64 (lpsOff ev.rws o) := by
              apply BitVec.eq_of_toNat_eq
              rw [hlpsN]
              exact TblWord.sw_hi _
            rw [hval]
            xrun hk
            ·
              rename_i hk4 hcmp
              have hkind : kindOf ev.rws o = 4 := by
                rw [idx_o' (by lia : 8 * o < 2 ^ 64)] at hk4
                exact TblWord.sw8_eq hk4
              obtain ⟨cvT, caps, rfl⟩ := crec_ind hok hkind
              have hlen : cvT.lps.length = (hs y.a.vs).length := by
                rw [idx_o' (by lia : 8 * lpsOff ev.rws o < 2 ^ 64)] at hcmp
                have h1 : BitVec.setWidth 64 (BitVec.setWidth 32 (ev.rws.getD (lpsOff ev.rws o) 0#64)) =
                    s.regs.rcx.toBitVec := by simpa using hcmp
                have hcnt' : fld (ev.rws.getD (lpsOff ev.rws o) 0#64) 0 32 = cvT.lps.length := hcnt
                have h2 := congrArg BitVec.toNat h1
                rw [TblWord.sw_low, hcnt', hcx] at h2
                simpa [hs] using h2
              refine wpS_callKX (ConLecheX86.F2.Prove.F7.KView.withEnv W)
                (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
                  ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
                  ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
                  ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ R)
                (by xtgt) hfnz
                { S := y.S, B := y.B, fe := y.fe, x := y.x, σ := y.σ, φ := φ', e := y.e, lo := y.lo,
                  lim := y.lim,
                  a := { C := ev.rb + BitVec.ofNat 64 o * 8#64, base := ev.rb,
                         vs := KLoc.buf y.a.buf y.a.vs, usL := hs y.a.vs, cvT := cvT, caps := caps, D := y.a.D } }
                ?_ h14 h15 ?_ ?_ hrep (Nat.le_trans hφ' hn) (Nat.le_trans hφ' htop) hlo ?_ hacc hxacc ?_ ?_
                (by simp [hdf]) ?_ ?_
              ·
                simp only [KAt, KCells, KnotWords, ConLecheX86.F2.Prove.F7.FNZB.xcells, KLoc.cells, BufCells]
                rw [hEv]
                simp only [EnvCells]
                rw [area_split8 (lo := y.lo) (r := s.regs.rsp.toBitVec - 24#64) (by rw [hsub24]; lia), e32]
                xent
              ·
                refine ⟨?_, ?_, ?_, ?_, hdec, ?_, ?_⟩
                · simp [callEntry, Reg64s.get64, Reg64s.set64]
                · simp [callEntry, Reg64s.get64, Reg64s.set64]
                · show (callEntry _ 0).noMem.regs.rdx.toBitVec = y.a.buf
                  rw [show (callEntry _ 0).noMem.regs.rdx = s.regs.rdx from by
                    simp [callEntry, Reg64s.get64, Reg64s.set64]]
                  exact hdx
                · show (callEntry _ 0).noMem.regs.rcx.toBitVec.toNat = (hs y.a.vs).length
                  rw [show (callEntry _ 0).noMem.regs.rcx = s.regs.rcx from by
                    simp [callEntry, Reg64s.get64, Reg64s.set64]]
                  simpa [hs] using hcx
                · exact liveE_of_decodeE ((hX _ _ _ _ hrep.2.2.1).2 _ _ hc)
                · show (callEntry _ 0).noMem.regs.r8.toBitVec = y.a.D
                  rw [show (callEntry _ 0).noMem.regs.r8 = s.regs.r8 from by
                    simp [callEntry, Reg64s.get64, Reg64s.set64]]
                  exact hr8D
              ·
                refine ⟨?_, ?_, Nat.le_of_lt hbuf.2.1, ?_⟩
                · rw [hev]
                  exact ⟨o, Or.inr ⟨by rw [TblWord.mul8], rfl, hok⟩⟩
                · simp [hs]
                · intro i hi
                  rw [getD_hs (by simpa [hs] using hi)]
              ·
                show y.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat
                rw [hsub24]
                lia
              ·
                rw [e32]
                exact harea.below (by lia)
              ·
                show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
                rw [hsub24]
                lia
              ·
                intro s'' v σ'' x'' φ'' hmodel hres' hrep' hgeom' hext' hφ'' hext'_pk
                refine Whnf.wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
                  ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
                  ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
                  ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
                  (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x'' ∗
                    (LimitCell y.S y.lim ∗ ConLecheX86.Prove.F7.FuelCell y.S φ'' ∗ TowerCell y.S y.e) ∗
                    BufCells y.a.buf y.a.vs ∗
                    memRegion y.lo ((s.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat)) ∗ R) ?_ ?_
                · simp only [KAt, KnotWords, ConLecheX86.F2.Prove.F7.FNZB.xcells, KLoc.cells, BufCells]
                  xent
                xrun hk
                xend
                refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) (!v) σ'' x'' φ'' ?_ (by simp [hdf]) hsaved hkept
                  ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
                · rw [hrt]
                  try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                · show iotaCase3HF2 y.fe y.e (K y.fe n y.e) y.a.D.toNat y.a.isK y.a.induct (hs y.a.vs) y.σ = _
                  rw [hisKf]
                  exact m_fnz hc hlen hmodel
                · exact xor1 hres'
                · exact hrep'
                · exact hgeom'
                · exact hext'
                · exact ⟨Nat.le_trans hφ'' hφ', hext'_pk⟩
                · rw [hrt]
                  simp only [KCells, KnotWords, caseSigD_xcells, BufCells]
                  exact ret_mem_knot (by lia) hm
              ·
                intro raa a' s'' hgu hmm
                exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hgu
                  hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (Whnf.end_any hmm (by xent))))
            ·
              rename_i hk4 hcmp
              have hkind : kindOf ev.rws o = 4 := by
                rw [idx_o' (by lia : 8 * o < 2 ^ 64)] at hk4
                exact TblWord.sw8_eq hk4
              obtain ⟨cvT, caps, rfl⟩ := crec_ind hok hkind
              have hcnt' : fld (ev.rws.getD (lpsOff ev.rws o) 0#64) 0 32 = cvT.lps.length := hcnt
              have hlen : cvT.lps.length ≠ (hs y.a.vs).length := by
                rw [idx_o' (by lia : 8 * lpsOff ev.rws o < 2 ^ 64)] at hcmp
                intro he
                refine absurd ?_ (by simpa using hcmp :
                  ¬(BitVec.setWidth 64 (BitVec.setWidth 32 (ev.rws.getD (lpsOff ev.rws o) 0#64)) =
                    s.regs.rcx.toBitVec))
                apply BitVec.eq_of_toNat_eq
                rw [TblWord.sw_low, hcnt', hcx, he]
                simp [hs]
              xend
              refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) true y.σ y.x φ' ?_ (by simp [hdf]) hsaved hkept
                ⟨?_, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ', fun _ _ _ => rfl⟩ ?_
              · rw [hrt]
                try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
              · show iotaCase3HF2 y.fe y.e (K y.fe n y.e) y.a.D.toNat y.a.isK y.a.induct (hs y.a.vs) y.σ = _
                rw [hisKf]
                exact m_len_ne hc hlen
              · rw [hrt]
                simp only [KCells, KnotWords, caseSigD_xcells]
                rw [hEv]
                simp only [EnvCells]
                exact ret_mem_find (by lia) hm
          ·
            rename_i hk4
            have hkind : kindOf ev.rws o ≠ 4 := by
              rw [idx_o' (by lia : 8 * o < 2 ^ 64)] at hk4
              exact TblWord.sw8_ne hk4
            have hnone : ∀ cvT caps, y.fe.findV y.σ.store y.a.induct ≠ some (.indInfo cvT caps) := by
              intro cvT caps hcc
              rw [hc] at hcc
              exact crec_not_ind hok hkind cvT caps (Option.some.inj hcc)
            xend
            refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) true y.σ y.x φ' ?_ (by simp [hdf]) hsaved hkept
              ⟨?_, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ', fun _ _ _ => rfl⟩ ?_
            · rw [hrt]
              try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            · show iotaCase3HF2 y.fe y.e (K y.fe n y.e) y.a.D.toNat y.a.isK y.a.induct (hs y.a.vs) y.σ = _
              rw [hisKf]
              exact m_none hnone
            · rw [hrt]
              simp only [KCells, KnotWords, caseSigD_xcells]
              rw [hEv]
              simp only [EnvCells]
              exact ret_mem_find (by lia) hm
      ·
        rename_i haf hz
        have hz' : s'.regs.rax.toBitVec = 0#64 := by simpa using hz
        have hnone : ∀ cvT caps, y.fe.findV y.σ.store y.a.induct ≠ some (.indInfo cvT caps) := by
          intro cvT caps hcc
          simp only [hcc] at hres
          exact absurd hz' (F2.Prove.Env.CRecAt.rax_ne_zero hrep.2.2.1.1 hres)
        xend
        refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) true y.σ y.x φ' ?_ (by simp [hdf]) hsaved hkept
          ⟨?_, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ', fun _ _ _ => rfl⟩ ?_
        · rw [hrt]
          try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · show iotaCase3HF2 y.fe y.e (K y.fe n y.e) y.a.D.toNat y.a.isK y.a.induct (hs y.a.vs) y.σ = _
          rw [hisKf]
          exact m_none hnone
        · rw [hrt]
          simp only [KCells, KnotWords, caseSigD_xcells]
          rw [hEv]
          exact ret_mem_find (by lia) hm
    ·
      intro raa a' s'' hgu hmm
      subst hFr
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hgu
        (by rw [callEntry_r14]; exact hsaved.2.2.2.2.1) (by rw [callEntry_r15]; exact hsaved.2.2.2.2.2) hkept
        (Whnf.end_any hmm (by simp only [FindRest, caseSigD_xcells]; xent))))
  ·
    xend
    have hisK : y.a.isK = true := by
      rename_i hne _
      have hne' : ¬(s.regs.rdi.toBitVec = 0#64) := by simpa using hne
      cases hb : y.a.isK with
      | false =>
        refine absurd ?_ hne'
        apply BitVec.eq_of_toNat_eq
        rw [hdi, hb]
        rfl
      | true => rfl
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) false y.σ y.x y.φ (by rw [hrt]) hdf hsaved hkept
      ⟨?_, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ ?_
    · show iotaCase3HF2 y.fe y.e (K y.fe n y.e) y.a.D.toNat y.a.isK y.a.induct (hs y.a.vs) y.σ = _
      rw [hisK]
      exact m_isK _ _ _ _ _ _ _
    · rw [hrt]
      simp only [KnotWords, LimitCell, caseSigD_xcells]
      simp only [h14, hrt] at hm
      exact ret_mem0 hm

/-- **`iota_case_at` (the code blocks) meets `iotaCaseAtK (KView.withEnv W) K n`**, given the two view facts
(`ULExtraOK W`) and the two callees' contracts. -/
theorem iota_case_at_meets_code {k : Nat} (hk : XInfixAt code k) (n : Nat) (hX : ULExtraOK W)
    (hf : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hfnz : (formerNeverZeroC W K n).Meets 0 (Kraken.Labels.label! "former_never_zero")) :
    (iotaCaseAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "iota_case_at") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts W K n y R ra t).runs_label
    (fun | .entry => r_entry W K hk n hX hf hfnz y R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
      hstk.ret (by lia)⟩ hmem

end Region

end ConLecheX86.F2.Prove.F7.IotaB.CaseAt
