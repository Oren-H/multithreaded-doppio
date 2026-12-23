import ConLecheX86Text.Lvl1
import ConLecheX86.Prove.F5c.Contracts
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MakerTail
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.M1.LinkBase
import ConLecheX86.M1.LinkIntern
import ConLecheX86.M3a.LevelInstLink
import X86WP.Loop.Tactic
import X86WP.Heap.Words
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.F5c
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell cacheWords)
open ConLecheX86.Prove.Store.MakerTail (call0_of_sat kid_lt kidHdr bit9_setWidth)

namespace ConLecheX86.Prove.Lvl.Subst

/-! ## The code (the reader's reading of the pinned text, by `rfl`) -/

/-! ## The contract of `lvl_subst_go` -/

/-- The ghost values of a walk call: the store, its arena image and the other tables' image, the two lists, their
length `n` (`r12`), the limit word, the stack area's bottom, the handle. -/
structure GArgs (V : Tables) where
  st : Store
  img : StoreImg
  vi : V.Img
  L : LPLists
  n : Nat
  lim : BitVec 64
  lo : BitVec 64
  h : Nat

/-- The memory of a call (arena `B`, state block `S`, entry `rsp` = `r`) at the images `img`, `vi`:
`lvlSubstC`'s `pre`. -/
def GCells (V : Tables) (L : LPLists) (lim lo B S r : BitVec 64) (img : StoreImg) (vi : V.Img) : SepProp :=
  StoreCells B S img ∗ V.cells S vi ∗ L.cells ∗ LimitCell S lim ∗ StackCells lo r

def GoPhi (V : Tables) (x : GArgs V) (S : BitVec 64) (r : Nat) (st' : Store) (img' : StoreImg) (vi' : V.Img) :
    Prop :=
  substLW x.st x.L.ksL x.L.vsL x.h = some (r, st') ∧ StoreImgOK st' img' ∧ V.ok st' img' vi' ∧ V.acc S vi' ∧
    StoreStep x.st st' x.img img' ∧ x.st.Ext st' ∧ (st'.decodeL r).isSome = true

/-- The static facts of a walk call. -/
def GStat (V : Tables) (x : GArgs V) : Prop :=
  StoreImgOK x.st x.img ∧ V.ok x.st x.img x.vi ∧ x.L.OK x.st x.img x.n ∧ (x.st.decodeL x.h).isSome = true ∧
    x.lo.toNat + 32 ≤ x.lim.toNat

variable [XHost]

def goC (V : Tables) : Contract (GArgs V) where
  pre x t := GCells V x.L x.lim x.lo t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi
  args x t := GStat V x ∧ t.regs.rbx.toBitVec = x.L.ks.addr t.regs.r15.toBitVec x.L.xb ∧
    t.regs.rbp.toBitVec = x.L.vs.addr t.regs.r15.toBitVec x.L.xb ∧ t.regs.r12.toBitVec.toNat = x.n ∧
    t.regs.rdi.toBitVec.toNat = x.h
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img,
    ⌜GoPhi V x t.regs.r14.toBitVec s.regs.rax.toBitVec.toNat st' img' vi'⌝ ∗
    GCells V x.L x.lim x.lo t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi'
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    x.L.acc ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- The contract for handles below `n` (the induction: every call goes to a smaller handle). -/
def goBelow (V : Tables) (n : Nat) : Contract (GArgs V) :=
  { goC V with args := fun x t => (goC V).args x t ∧ x.h < n }

/-! ## The store: images grow, store steps -/

omit [XHost] in
theorem grow_refl (img : StoreImg) : Grow img img :=
  ⟨rfl, fun _ _ => rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [XHost] in
theorem ext_refl (st : Store) : st.Ext st := ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩

omit [XHost] in
theorem step_refl (st : Store) (img : StoreImg) : StoreStep st st img img := by
  refine StoreStep.mk' (grow_refl img) ?_ rfl rfl rfl (ConLecheX86.Prove.View.StoreStepR.refl st)
  intro _ _ h1 h2; rw [h1] at h2; cases h2

/-! ## The model: `substLW` by cases, `lpLookupS` -/

omit [XHost] in
theorem substLW_param {st : Store} {ks us : List Handle} {h nm : Handle} (hlp : st.hasLP h = true)
    (hv : st.viewL? h = some (.param nm)) : substLW st ks us h = some ((lpLookupS ks us nm).getD h, st) := by
  rw [substLW]; simp [hlp, hv]

omit [XHost] in
/-- The first `i` with `ks[i] = nm` (inside both lists): the lookup gives `us[i]`. -/
theorem look_found {nm : Handle} :
    ∀ (ks us : List Handle) (i : Nat), i < ks.length → i < us.length → (∀ j, j < i → ks.getD j 0 ≠ nm) →
      ks.getD i 0 = nm → lpLookupS ks us nm = some (us.getD i 0)
  | [], _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | k :: ks, u :: us, 0, _, _, _, hk => by
    simp only [List.getD_cons_zero] at hk
    simp [lpLookupS, hk]
  | k :: ks, u :: us, i + 1, h1, h2, hne, hk => by
    have h0 := hne 0 (Nat.succ_pos _)
    simp only [List.getD_cons_zero] at h0
    simp only [lpLookupS, beq_iff_eq, h0, ite_false, List.getD_cons_succ]
    exact look_found ks us i (by simp at h1; omega) (by simp at h2; omega)
      (fun j hj => by have := hne (j + 1) (by omega); simpa using this) (by simpa using hk)

omit [XHost] in
/-- No `ks[i] = nm` inside both lists: the lookup gives nothing. -/
theorem look_none {nm : Handle} :
    ∀ (ks us : List Handle), (∀ j, j < min ks.length us.length → ks.getD j 0 ≠ nm) → lpLookupS ks us nm = none
  | [], _, _ => by simp [lpLookupS]
  | _ :: _, [], _ => by simp [lpLookupS]
  | k :: ks, u :: us, hne => by
    have h0 := hne 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    simp only [lpLookupS, beq_iff_eq, h0, ite_false]
    exact look_none ks us (fun j hj => by
      have := hne (j + 1) (by simp only [List.length_cons]; omega); simpa using this)

omit [XHost] in
theorem getD_mem_take {us : List Handle} {i n : Nat} (hi : i < n) (hn : n ≤ us.length) :
    us.getD i 0 ∈ us.take n := by
  have h1 : i < (us.take n).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < us.length), Option.getD_some]
  exact List.mem_iff_getElem.mpr ⟨i, h1, by simp⟩

/-! ## The post: putting it together -/

omit [XHost] in
theorem goPost_intro {V : Tables} {x : GArgs V} {S B r : BitVec 64} {rax : Nat} {st' : Store} {img' : StoreImg}
    {vi' : V.Img} (hφ : GoPhi V x S rax st' img' vi') :
    GCells V x.L x.lim x.lo B S r img' vi' ⊢ ∃∗ st' : Store, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img,
      ⌜GoPhi V x S rax st' img' vi'⌝ ∗ GCells V x.L x.lim x.lo B S r img' vi' :=
  entails_trans (pure_intro hφ)
    (entails_trans (sepExists_intro (P := fun vi' => ⌜GoPhi V x S rax st' img' vi'⌝ ∗
        GCells V x.L x.lim x.lo B S r img' vi') vi')
      (entails_trans (sepExists_intro (P := fun img' => ∃∗ vi', ⌜GoPhi V x S rax st' img' vi'⌝ ∗
          GCells V x.L x.lim x.lo B S r img' vi') img')
        (sepExists_intro (P := fun st' => ∃∗ img', ∃∗ vi', ⌜GoPhi V x S rax st' img' vi'⌝ ∗
          GCells V x.L x.lim x.lo B S r img' vi') st')))

/-! ## The tail jump to a maker -/

/-! ## Returns and give-ups of the walk -/

/-- **A return of the walk** to `ra` from its entry frame: the System V return with the post (the answer and the
images `img'`, `vi'` of `st'`, `hφ`) and the stack area whole. -/
theorem ret_go {V : Tables} {m : Nat} {x : GArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {st' : Store} {img' : StoreImg} {vi' : V.Img}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : GoPhi V x t.regs.r14.toBitVec st.regs.rax.toBitVec.toNat st' img' vi')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (GCells V x.L x.lim x.lo t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' ∗ R)) :
    (goBelow V m).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
  rw [memRegion_zero, emp_sepConj]
  exact SepProp.Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (goPost_intro hφ))) hm

/-! ## Reading a level node in the arena -/

omit [XHost] in
theorem u32Of_lt (W : List (BitVec 64)) (m : Nat) : u32Of W m < 2 ^ 32 := Nat.mod_lt _ (by decide)

/-! ## Opening the walk's post -/

/-! ## The cut table of the walk -/

inductive Cut | entry | param | look | succ | bin

/-! ## Values the loop reads -/

omit [XHost] in
/-- A 4-byte load at the u32 cell `m` of a word list (`(%rbx,%rcx,4)`), as the normaliser writes it. -/
theorem rd32 {W : List (BitVec 64)} {B ea : BitVec 64} {m : Nat} (h : (ea - B).toNat = 4 * m) :
    BitVec.setWidth 32 (W.getD ((ea - B).toNat / 8) 0#64 >>> (8 * ((ea - B).toNat % 8))) =
      BitVec.ofNat 32 (u32Of W m) := by
  rw [h]
  have e1 : 4 * m / 8 = m / 2 := by omega
  have e2 : 8 * (4 * m % 8) = 32 * (m % 2) := by omega
  rw [e1, e2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, u32Of, Nat.shiftRight_eq_div_pow]
  have : (W.getD (m / 2) 0#64).toNat / 2 ^ (32 * (m % 2)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  omega

omit [XHost] in
/-- A 32-bit compare of `eax` (holding `nm`) with a u32 value `k`. -/
theorem eq32 {r : BitVec 64} {nm k : Nat} (hr : r.toNat = nm) (hnm : nm < 2 ^ 32) (hk : k < 2 ^ 32) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 k ↔ nm = k := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

omit [XHost] in
/-- The self return's post (no maker called: the store as it was). -/
theorem self_phi {V : Tables} {x : GArgs V} {S : BitVec 64} {r : Nat} (hok : StoreImgOK x.st x.img)
    (hV : V.ok x.st x.img x.vi) (hVA : V.acc S x.vi) (hm : substLW x.st x.L.ksL x.L.vsL x.h = some (r, x.st))
    (hd : (x.st.decodeL r).isSome = true) : GoPhi V x S r x.st x.img x.vi :=
  ⟨hm, hok, hV, hVA, step_refl _ _, ext_refl _, hd⟩

set_option hygiene false in
/-- The memory of a return from the entry frame (the stack area untouched). -/
macro "xret_mem" : tactic => `(tactic| (
  simp only [GCells, StoreCells, HotCells, LPLists.cells, LimitCell, StackCells]
  rw [← h14, ← h15]
  rw [hsp] at hm
  xsep hm))

omit [XHost] in
/-- A 32-bit value, zero-extended to 64 bits, as a number. -/
theorem setW_ofNat {k : Nat} (hk : k < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat = k := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- A 4-byte load at the cell `i` of a read-only u32 cell list (a `ULoc.buf`, after `words32RO_splitB` has put
the cell at the effective address): the element read is the list's handle `i`, as a 32-bit value. -/
theorem rd32buf {cs : List (BitVec 32)} {L : List Handle} {i : Nat} (h : (cs.getD i 0).toNat = L.getD i 0) :
    cs.getD i 0#32 = BitVec.ofNat 32 (L.getD i 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h]
  exact (Nat.mod_eq_of_lt (cs.getD i 0).isLt).symm

set_option hygiene false in
/-- A `ULoc.buf` list of names: its cells split around the cell `rcx`, at the base register (`xsep` and the load
compare addresses as written), with the cell's read permission. `skip` for the three word-list placements. -/
macro "look_split_k" : tactic => `(tactic|
  first
    | (have hrk : RdOK s.regs.rbx.toBitVec (4 * kcs.length) := by rw [hbx]; exact hkacc
       rw [← hbx,
         ConLecheX86.Prove.F9.words32RO_splitB s.regs.rbx.toBitVec s.regs.rcx.toBitVec kcs (by omega)])
    | skip)

set_option hygiene false in
/-- The same for a `ULoc.buf` list of levels (`%rbp`). -/
macro "look_split_v" : tactic => `(tactic|
  first
    | (have hrv : RdOK s.regs.rbp.toBitVec (4 * vcs.length) := by rw [hbp]; exact hvacc
       rw [← hbp,
         ConLecheX86.Prove.F9.words32RO_splitB s.regs.rbp.toBitVec s.regs.rcx.toBitVec vcs (by omega)])
    | skip)

set_option hygiene false in
/-- Undo both splits in the memory hypothesis, back to `ULoc.cells` as the target writes it. -/
macro "look_join" : tactic => `(tactic| (
  first
    | rw [← ConLecheX86.Prove.F9.words32RO_splitB s.regs.rbx.toBitVec s.regs.rcx.toBitVec kcs (by omega),
        hbx] at hm
    | skip
  first
    | rw [← ConLecheX86.Prove.F9.words32RO_splitB s.regs.rbp.toBitVec s.regs.rcx.toBitVec vcs (by omega),
        hbp] at hm
    | skip))

set_option hygiene false in
/-- The memory of a return from the entry frame inside `r_look`: the lists' own cells (`ULoc.cells`: `emp` for
`arena` and `ext`, the word list for `ro`, the u32 cells for `buf`) written the way the case split left them. -/
macro "xret_mem_look" : tactic => `(tactic| (
  simp only [GCells, StoreCells, HotCells, LPLists.cells, LimitCell, StackCells]
  simp only [hksl, hvsl, ULoc.cells, emp_sepConj, sepConj_emp]
  rw [← h14, ← h15]
  rw [hsp] at hm
  look_join
  xsep hm))

set_option hygiene false in
/-- The loop's body, the same in the sixteen placements of the two lists (`KB`, `VB`: the bases of the word lists
the cells lie in, for the three word-list placements of each list; anything for a `buf`, where the `have`s that
name them are skipped). -/
macro "look_body" KB:term:max VB:term:max : tactic => `(tactic| (
  first
    | (have hbxN : s.regs.rbx.toBitVec.toNat = (BitVec.toNat $KB + 4 * q) % 2 ^ 64 := by
         rw [hbx, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    | skip
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.rcx.toBitVec = s.regs.r12.toBitVec›; omega
    try clear hbxN
    xrun hk
    xend
    have hax' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
      simp only [BitVec.toNat_setWidth]; omega
    refine ret_go (by show _ + _ = _; rw [hsp]) hdf hsaved hkept (self_phi hok hV (h14 ▸ hVA) ?_ ?_) ?_
    · try dsimp only
      rw [hax', substLW_param hlp hv, look_none _ _ (fun j hj => hne j (by omega))]; rfl
    · try dsimp only
      rw [hax']; exact hdh
    · xret_mem_look
  · have hilt : i < x.n := by
      have h := ‹(s.regs.rcx.toBitVec == s.regs.r12.toBitVec) = false›
      have : s.regs.rcx.toBitVec.toNat ≠ s.regs.r12.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      omega
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    look_split_k
    xstep 1
    xstep 1
    ·
      rename_i hb
      first
        | (have hoffK : (s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 4#64 - $KB).toNat = 4 * (q + i) := by
             simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
           rw [rd32 hoffK, hkv i hilt] at hb)
        | (rw [hcx, rd32buf (hkv i hilt)] at hb)
      have hkeq : nm = x.L.ksL.getD i 0 := (eq32 hax hnm hklt).mp hb
      try clear hbxN
      try clear hoffK hbx
      first
        | (have hbpN : s.regs.rbp.toBitVec.toNat = (BitVec.toNat $VB + 4 * q') % 2 ^ 64 := by
             rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        | skip
      look_split_v
      xrun hk
      xend
      first
        | (have hoffV : (s.regs.rbp.toBitVec + s.regs.rcx.toBitVec * 4#64 - $VB).toNat = 4 * (q' + i) := by
             simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
        | skip
      refine ret_go (by show _ + _ = _; rw [hsp]) hdf hsaved hkept
        ⟨?_, hok, hV, h14 ▸ hVA, step_refl _ _, ext_refl _, ?_⟩ ?_
      · try dsimp only
        first
          | (rw [rd32 hoffV, hvv i hilt, setW_ofNat hvlt])
          | (rw [hcx, rd32buf (hvv i hilt), setW_ofNat hvlt])
        rw [substLW_param hlp hv,
          look_found _ _ i (by omega) (by omega) (fun j hj => hne j hj) hkeq.symm]
        rfl
      · try dsimp only
        first
          | (rw [rd32 hoffV, hvv i hilt, setW_ofNat hvlt])
          | (rw [hcx, rd32buf (hvv i hilt), setW_ofNat hvlt])
        exact hdec _ (getD_mem_take hilt (by omega))
      · xret_mem_look
    ·
      rename_i hb
      first
        | (have hoffK : (s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 4#64 - $KB).toNat = 4 * (q + i) := by
             simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
           rw [rd32 hoffK, hkv i hilt] at hb)
        | (rw [hcx, rd32buf (hkv i hilt)] at hb)
      have hkne : nm ≠ x.L.ksL.getD i 0 := fun h => by
        rw [(eq32 hax hnm hklt).mpr h] at hb; simp at hb
      try clear hbxN
      have hn64 := s.regs.r12.toBitVec.isLt
      xrun hk
      xcut .look
      · refine ⟨hAt, nm, i + 1, hv, hnm, hax, ?_, hilt, ?_⟩
        · try dsimp only
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
          · exact hne j hj
          · subst hj; exact fun h => hkne h.symm
      · simp only [goBelow, goC, GCells, StoreCells, HotCells, LPLists.cells, LimitCell, StackCells,
          MachineData.noMem]
        simp only [hksl, hvsl, ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h14, ← h15]
        look_join
        xsep hm
      · try dsimp only
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- The common start of the sixteen placements of `r_look`: the entry, the assertion's facts, the cut's memory
unfolded, and the two lists' placements (`hksl`, `hvsl`) put into their facts and into the memory. -/
macro "look_pre" : tactic => `(tactic| (
  xenter hk
  obtain ⟨hAt, nm, i, hv, hnm, hax, hcx, hin, hne⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨⟨hok, hV, hL, hdh, hlim⟩, hbx, hbp, h12n, hdi⟩, hun⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa⟩, hstk, hlp, hg⟩ := id hAt
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1; rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by bv_omega] at this
    exact this
  obtain ⟨hn, hks, hvs, hdec, hxb⟩ := id hL
  have hcap := hok.wf.cap_le
  have hlen := hok.arena.len
  have htop := hok.wf.top_le
  have htop' := hok.top
  have hh32 := (kid_lt hok (ConLecheX86.Link.isSome_nodes_of_decodeL hdh)).2
  have hrb : RdOK s.regs.r15.toBitVec (8 * x.img.ws.length) := RdOK.of_wr hBw
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLA.1
  have hkacc := hLA.2.1
  have hvacc := hLA.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  simp only [goBelow, goC, GCells, StoreCells, HotCells, LPLists.cells, LimitCell, StackCells, MachineData.noMem]
  rw [← h14, ← h15]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ULoc.addr] at hbx hbp
  simp only [ULoc.acc] at hkacc hvacc
  simp only [hksl, hvsl, ULoc.cells, emp_sepConj, sepConj_emp]))

/-! ## The entry: the guard, the cutoff, the dispatch on the tag -/

/-! ## A parameter: its name, then the loop -/

/-! ## The frames of the recursive arms: the stack area split -/

/-! ## The children of a node, and its words in a grown image -/

/-! ## A `succ` node: the child by a recursive call, then the maker or the node itself -/

/-! ## A `max` or `imax` node: both children by recursive calls, then the maker or the node itself -/

/-! ## The walk, by induction on the handle -/

end ConLecheX86.Prove.Lvl.Subst
