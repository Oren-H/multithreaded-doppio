import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.KeepC
import ConLecheX86.F2.Prove.F5c.ILPCode
import ConLecheX86.F2.Prove.F5c.ILPGoFacts
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F5c.ILPTopFacts
import ConLecheX86.Prove.F5c.ILPTop
import ConLecheX86.Prove.Walk.Wrap

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.F5c (LPLists ULoc u32Of StackCells StackFit WalkCells kILP)
open ConLecheX86.F2.Prove.F5c (LPArgs LPMem LPPre LPAcc ilpC ilpGoC)

namespace ConLecheX86.F2.Prove.F5c.ILPTop

variable [XHost]

/-- `ilpGoKC` with the kept clause asked only when `p` holds. -/
def ilpGoPC (V : Tables2) (p : Prop) : Contract (LPArgs V) :=
  { ilpGoC V with
    post := fun x t s => ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
      ⌜instLPGoTF2 x.L.ksL x.L.vsL t.regs.rdi.toBitVec.toNat { st := x.st, tab := lpTabOf x.gen x.ws } =
          some (s.regs.rax.toBitVec.toNat, { st := st', tab := lpTabOf x.gen ws' }) ∧
        StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
        ws'.length = aWords ∧ StampsLe x.gen ws' ∧ LPTabDec st' (lpTabOf x.gen ws') ∧
        (p → LiveFrom 0 x.gen x.ws x.gen ws')⌝ ∗
      LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' x.gen ws' }

/-- `ilpKC` with the kept clause asked only when `p` holds. -/
def ilpPC (V : Tables2) (p : Prop) : Contract (LPArgs V) :=
  { ilpC V with
    post := fun x t s => ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
      ∃∗ ws' : List (BitVec 64),
      ⌜instLPWTF2 memoAlways x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
        StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
        ws'.length = aWords ∧ StampsLe gen' ws' ∧ (p → LiveFrom 0 x.gen x.ws gen' ws')⌝ ∗
      LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' gen' ws' }

theorem ilpGoPC_true (V : Tables2) : ilpGoPC V True = ilpGoKC V := by
  simp only [ilpGoPC, ilpGoKC, true_imp_iff]

theorem ilpGoPC_false (V : Tables2) : ilpGoPC V False = ilpGoC V := by
  simp only [ilpGoPC, ilpGoC, false_imp_iff, and_true]

theorem ilpPC_true (V : Tables2) : ilpPC V True = ilpKC V := by
  simp only [ilpPC, ilpKC, true_imp_iff]

theorem ilpPC_false (V : Tables2) : ilpPC V False = ilpC V := by
  simp only [ilpPC, ilpC, false_imp_iff, and_true]

/-- The entry's facts, at every cut. -/
def TFacts (V : Tables2) (x : LPArgs V) (t : MachineData) : Prop :=
  t.df = false ∧ (ilpC V).args x t ∧ (ilpC V).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The three words pushed at the entry: the caller's `rbx rbp r12`. -/
def Pushed3 (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec)

/-- The cells of a call besides the stack, at the generation `g` and the area `ws`. -/
def TCells {V : Tables2} (x : LPArgs V) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ x.L.cells ∗
    LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec g x.wbase ws

/-- The registers at `inst_lparams__idl` and `inst_lparams__walk`: the entry's, `rax` = the zero-extended `e`,
`hasLP e`. (`r8 r9 r10` and the flags are free.) -/
def IdRegs (V : Tables2) (x : LPArgs V) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧
    s.regs.rcx = t.regs.rcx ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ TFacts V x t ∧
    s.regs.rax.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rcx.toBitVec) ∧
    x.st.hasLP t.regs.rcx.toBitVec.toNat = true

inductive Cut | entry | idl (i : Nat) | walk | begun (g : BitVec 32) (ws : List (BitVec 64))

def cuts (V : Tables2) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "inst_lparams" | .idl _ => "inst_lparams__idl" | .walk => "inst_lparams__walk"
    | .begun .. => "inst_lparams__begun"
  pre
    | .entry => fun s => s = t ∧ TFacts V x t
    | .idl i => fun s => IdRegs V x t s ∧ s.regs.r8.toBitVec.toNat = i ∧ i ≤ x.n ∧
        ∀ j, j < i → IdPair x.st x.L.ksL x.L.vsL j
    | .walk => fun s => IdRegs V x t s ∧ ∃ j, j < x.n ∧ ¬ IdPair x.st x.L.ksL x.L.vsL j
    | .begun g ws => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbx = t.regs.rdi ∧
        s.regs.rbp = t.regs.rsi ∧ s.regs.r12 = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.r13 = t.regs.r13 ∧
        s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ TFacts V x t ∧
        x.st.hasLP t.regs.rcx.toBitVec.toNat = true ∧ ws.length = aWords ∧
        MemoOK (fun _ _ => False) kILP g ws ∧ StampsLe g ws ∧ LiveFrom 0 x.gen x.ws g ws ∧
        ∃ j, j < x.n ∧ ¬ IdPair x.st x.L.ksL x.L.vsL j
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ilpC V).pre x t.noMem ∗ R))
    | .idl _ | .walk => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((ilpC V).pre x t.noMem ∗ R))
    | .begun g ws => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 t ∗
        StackCells x.lo (t.regs.rsp.toBitVec - 32#64) ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        (TCells x t g ws ∗ R))
  meas
    | .entry => fun _ => x.n + 4 | .idl i => fun _ => x.n + 3 - i | .walk => fun _ => 2 | .begun .. => fun _ => 1

theorem ilpC_pre (V : Tables2) (x : LPArgs V) (t : MachineData) :
    (ilpC V).pre x t.noMem = LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi
      x.gen x.ws := rfl

theorem lpMem_eq {V : Tables2} (x : LPArgs V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img) (g : BitVec 32)
    (ws : List (BitVec 64)) :
    LPMem x B S r img vi g ws = (StoreCells2 B S img ∗ V.cells S vi ∗ x.L.cells ∗ LimitCell S x.lim ∗
      WalkCells S g x.wbase ws ∗ StackCells x.lo r) := rfl

/-- The return of `inst_lparams`. -/
theorem top_ret {V : Tables2} {p : Prop} {x : LPArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32) (ws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : instLPWTF2 memoAlways x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ (p → LiveFrom 0 x.gen x.ws gen' ws'))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' gen' ws' ∗ R)) :
    (ilpPC V p).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right gen' (Entails.sepExists_right ws' (SepProp.pure_intro hres)))))

omit [XHost] in
/-- The header unit's bit 9 (`testl $512, 0(%r15,%rcx,4)`) of a decoded node is its `hasLP`. -/
theorem lp_bit {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hd : (st.decodeE h).isSome) :
    ((img.us.getD h 0#32 &&& 512#32) == 0#32) = !st.hasLP h := by
  have e : img.us.getD h 0#32 = BitVec.setWidth 32 (hdrAt img.us h) := by
    apply BitVec.eq_of_toNat_eq
    simp only [hdrAt, BitVec.toNat_setWidth]
    have := (img.us.getD h 0#32).isLt
    show _ = (img.us.getD h 0#32).toNat % 2 ^ 64 % 2 ^ 32
    omega
  rw [e, ConLecheX86.Prove.F5c.ILPTop.bit9]
  cases hq : st.nodes[h]? with
  | none => rw [ConLecheX86.Link.decodeE_none hq] at hd; cases hd
  | some ent =>
    have hlp : (fld (hdrAt img.us h) 9 1 = 1) = (ent.hdr.lp = true) := (hok.arena.node h ent hq).1.lp
    have e : st.hasLP h = ent.hdr.lp := by
      show ((st.nodes[h]?.map Entry.hdr).getD {}).lp = _
      rw [hq]; rfl
    rw [e]
    by_cases hb : fld (hdrAt img.us h) 9 1 = 1
    · have := hlp ▸ hb; rw [decide_eq_true hb, this]
    · have h2 : ¬ ent.hdr.lp = true := fun h' => hb (hlp ▸ h')
      rw [decide_eq_false hb, Bool.eq_false_iff.mpr h2]

omit [XHost] in
/-- A level handle that decodes: its view, its header unit's low byte is its tag, its units lie in the arena, and a
`param n` node holds `n` (a handle below it) in unit `v + 2`. -/
theorem lvl_fact {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {v : Nat} (hd : (st.decodeL v).isSome) :
    ∃ lv, st.viewL? v = some lv ∧ (img.us.getD v 0).toNat % 256 = tagOf (.l lv) ∧ v + 3 ≤ img.us.length ∧
      v < 2 ^ 32 ∧ ∀ n, lv = .param n → n < v ∧ img.us.getD (v + 2) 0 = BitVec.ofNat 32 n := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hd
  have hview : ∃ lv, st.viewL? v = some lv := by
    cases L with
    | zero => exact ⟨_, ConLecheX86.Link.decodeL_inv hL⟩
    | succ _ => obtain ⟨a, hv, -⟩ := ConLecheX86.Link.decodeL_inv hL; exact ⟨_, hv⟩
    | max _ _ => obtain ⟨a, b, hv, -⟩ := ConLecheX86.Link.decodeL_inv hL; exact ⟨_, hv⟩
    | imax _ _ => obtain ⟨a, b, hv, -⟩ := ConLecheX86.Link.decodeL_inv hL; exact ⟨_, hv⟩
    | param _ => obtain ⟨a, hv, -⟩ := ConLecheX86.Link.decodeL_inv hL; exact ⟨_, hv⟩
  obtain ⟨lv, hv⟩ := hview
  have hnode : st.node? v = some (.l lv) := by
    unfold Store.viewL? at hv
    split at hv
    · rename_i lv' h'; cases hv; exact h'
    · cases hv
  obtain ⟨ent, hent, hen⟩ := node?_eq_some hnode
  obtain ⟨hH, hF⟩ := hok.arena.node v ent hent
  have h1 := hok.wf2.span v ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  have hu : ent.node.units = 6 := by rw [hen]; rfl
  simp only [Handle] at h1
  refine ⟨lv, hv, ?_, by omega, by omega, ?_⟩
  · rw [← fld_hdrAt_tag, hH.tag, hen]
  · intro n hn
    subst hn
    have hlt : n < v := by
      cases L with
      | param _ =>
        obtain ⟨nh, hv', hlt, -⟩ := ConLecheX86.Link.decodeL_inv hL
        rw [hv] at hv'; cases hv'; exact hlt
      | zero => have := ConLecheX86.Link.decodeL_inv hL; rw [hv] at this; cases this
      | succ _ => obtain ⟨a, hv', -⟩ := ConLecheX86.Link.decodeL_inv hL; rw [hv] at hv'; cases hv'
      | max _ _ => obtain ⟨a, b, hv', -⟩ := ConLecheX86.Link.decodeL_inv hL; rw [hv] at hv'; cases hv'
      | imax _ _ => obtain ⟨a, b, hv', -⟩ := ConLecheX86.Link.decodeL_inv hL; rw [hv] at hv'; cases hv'
    rw [hen] at hF
    simp only [Handle] at hlt
    exact ⟨hlt, (u64At_pack hF (by omega) (by decide)).1⟩

omit [XHost] in
theorem u32eq {us : List (BitVec 32)} {j v : Nat} (h : (us.getD j 0).toNat = v) :
    us.getD j 0#32 = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h]
  exact (Nat.mod_eq_of_lt (us.getD j 0).isLt).symm

omit [XHost] in
theorem setW64 {v : Nat} (h : v < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem getD_mem_take {us : List Handle} {i n : Nat} (hi : i < n) (hn : n ≤ us.length) :
    us.getD i 0 ∈ us.take n := by
  have h1 : i < (us.take n).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < us.length), Option.getD_some]
  exact List.mem_iff_getElem.mpr ⟨i, h1, by simp⟩

omit [XHost] in
theorem tag20 {lv : NodeL} (h : BitVec.ofNat 32 (tagOf (.l lv)) = 20#32) : ∃ n, lv = .param n := by
  cases lv with
  | param n => exact ⟨n, rfl⟩
  | _ => simp only [tagOf] at h; exact absurd h (by decide)

omit [XHost] in
theorem ofNat32_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro h; rw [h]

/-! ## The identity test over `n = min |ks| |vs|` pairs (ILPTopFacts' forms take `|ks| = |vs| = n`) -/

theorem pushed3_eq (t : MachineData) : Pushed3 t =
    (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec)) := rfl

theorem tCells_eq {V : Tables2} (x : LPArgs V) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) :
    TCells x t g ws = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
      x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec g x.wbase ws) := rfl

theorem goC_pre (V : Tables2) (p : Prop) (x : LPArgs V) (t : MachineData) :
    (ilpGoPC V p).pre x t = LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi
      x.gen x.ws := rfl

omit [XHost] in
theorem lpIdPairs_true_min {st : Store} : ∀ {ks us : List Handle} {n : Nat}, n = min ks.length us.length →
    (∀ j, j < n → IdPair st ks us j) → lpIdPairs st ks us = true
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | k :: ks, u :: us, n, hn, h => by
    simp only [List.length_cons] at hn
    have h0 := h 0 (by omega)
    unfold IdPair at h0
    simp only [List.getD_cons_zero] at h0
    unfold lpIdPairs
    rw [h0]
    simp only [beq_self_eq_true, Bool.true_and]
    exact lpIdPairs_true_min (n := n - 1) (by omega)
      (fun j hj => by
        have := h (j + 1) (by omega)
        unfold IdPair at this ⊢
        simpa only [List.getD_cons_succ] using this)

omit [XHost] in
theorem lpIdPairs_false_min {st : Store} : ∀ {ks us : List Handle} {n : Nat}, n = min ks.length us.length →
    (∃ j, j < n ∧ ¬ IdPair st ks us j) → lpIdPairs st ks us = false
  | [], _, n, hn, ⟨j, hj, _⟩ => by simp only [List.length_nil, Nat.zero_min] at hn; omega
  | _ :: _, [], n, hn, ⟨j, hj, _⟩ => by simp only [List.length_nil, Nat.min_zero] at hn; omega
  | k :: ks, u :: us, n, hn, ⟨j, hj, hne⟩ => by
    simp only [List.length_cons] at hn
    unfold lpIdPairs
    cases hv : st.viewL? u with
    | none => rfl
    | some l =>
      cases l with
      | param m =>
        simp only
        cases hb : (m == k)
        · rfl
        · simp only [Bool.true_and]
          have hmk : m = k := by simpa using hb
          cases j with
          | zero =>
            exfalso; apply hne
            unfold IdPair
            simp only [List.getD_cons_zero]
            rw [hv, hmk]
          | succ j =>
            exact lpIdPairs_false_min (n := n - 1) (by omega)
              ⟨j, by omega, fun hj' => hne (by
                unfold IdPair at hj' ⊢
                simpa only [List.getD_cons_succ] using hj')⟩
      | _ => rfl

omit [XHost] in
/-- The identity cut over `n = min |ks| |us|` pairs. -/
theorem wt_id_min {p : MemoPolicy} {st : Store} {ks us : List Handle} {n : Nat} {e : Handle}
    (hn : n = min ks.length us.length) (hid : ∀ j, j < n → IdPair st ks us j) :
    instLPWTF2 p st ks us e = some (e, st) := by
  unfold instLPWTF2
  rw [lpIdPairs_true_min hn hid]
  split <;> rfl

omit [XHost] in
/-- The walk from the empty table, over `n = min |ks| |us|` pairs. -/
theorem wt_of_go_min {p : MemoPolicy} {st st' : Store} {ks us : List Handle} {n : Nat} {e r : Handle}
    {g : BitVec 32} {ws ws' : List (BitVec 64)} (hl : st.hasLP e = true)
    (hn : n = min ks.length us.length) (hne : ∃ j, j < n ∧ ¬ IdPair st ks us j)
    (hd : MemoOK (fun _ _ => False) kILP g ws)
    (hrun : instLPGoTF2 ks us e { st := st, tab := lpTabOf g ws } = some (r, { st := st', tab := lpTabOf g ws' })) :
    instLPWTF2 p st ks us e = some (r, st') := by
  rw [lpTabOf_dead hd] at hrun
  unfold instLPWTF2
  rw [lpIdPairs_false_min hn hne]
  simp only [hl, Bool.not_true, Bool.false_eq_true, ite_false]
  have h0 : ({ st := st } : ILPS) = { st := st, tab := fun _ => none } := rfl
  rw [h0, hrun]

omit [XHost] in
theorem zext32 {r : BitVec 64} (h : r.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
  simp only [BitVec.toNat_setWidth]; omega

set_option maxHeartbeats 4000000 in
theorem r_entry {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks, hvs, hn⟩, hcx, ⟨E, hE⟩, hlim, hfit⟩,
    ⟨hacc, hvacc, hLacc, hwacc, harea⟩, hal⟩ := id hF
  have hd : (x.st.decodeE s.regs.rcx.toBitVec.toNat).isSome := by rw [hE]; rfl
  obtain ⟨-, hcw, -⟩ := kid_facts2 hok hd
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := RdOK.of_wr hacc.2.1
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 32) hfit
  have hlp := lp_bit hok hd
  rw [ilpC_pre, lpMem_eq]
  simp only [StoreCells2]
  xrun hk
  ·
    have h1 : (x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32 &&& 512#32 == 0#32) = false := by assumption
    have hl : x.st.hasLP s.regs.rcx.toBitVec.toNat = true := by
      rw [hlp] at h1; simpa using h1
    xcut (.idl 0)
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hF, rfl, hl⟩, by first | rfl | trivial,
        Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · rw [ilpC_pre, lpMem_eq]
      simp only [StoreCells2]
      xsep hm
    · omega
  ·
    have h1 : x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32 &&& 512#32 = 0#32 := by assumption
    have hl : x.st.hasLP s.regs.rcx.toBitVec.toNat = false := by
      have h2 := hlp; rw [h1] at h2; simpa using h2
    xend
    refine top_ret x.st x.img x.vi x.gen x.ws rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      ⟨?_, hok, hvok, hvacc, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, fun _ => LiveFrom.refl _ _ _⟩ ?_
    · rw [wt_cut hl]
      show some (s.regs.rcx.toBitVec.toNat, x.st) =
        some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat, x.st)
      rw [zext32 hcx]
    · rw [lpMem_eq]
      simp only [StoreCells2]
      xsep hm

end ConLecheX86.F2.Prove.F5c.ILPTop
