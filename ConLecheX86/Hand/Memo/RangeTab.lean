import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.TabTail

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Range
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.Range

/-- The size mark of a node: the second byte of its first unit. -/
def markOf (us : List (BitVec 32)) (h : Nat) : BitVec 8 := (us.getD h 0#32 >>> 8).setWidth 8

/-- The code's test of the mark, taken. -/
theorem markOf_lt {us : List (BitVec 32)} {h : Nat} (hh : (BitVec.setWidth 8 (us.getD h 0#32 >>> 8)).ult 240#8 = true) : (markOf us h).toNat < 240 := by
  simpa [markOf, BitVec.ult] using hh

/-- The code's test of the mark, not taken. -/
theorem markOf_ge {us : List (BitVec 32)} {h : Nat} (hh : (BitVec.setWidth 8 (us.getD h 0#32 >>> 8)).ult 240#8 = false) : 240 ≤ (markOf us h).toNat := by
  simpa [markOf, BitVec.ult] using hh

/-- The handles of cells. -/
def arrOf (cs : List (BitVec 32)) : Array Handle := (cs.map (fun v => v.toNat)).toArray

theorem size_arrOf (cs : List (BitVec 32)) : (arrOf cs).size = cs.length := by simp [arrOf]

theorem arrOf_append (lows cs : List (BitVec 32)) : arrOf (lows ++ cs) = arrOf lows ++ arrOf cs := by simp [arrOf]

/-- The generation that the next walk with the table opens. -/
def nextGen (g : BitVec 32) : BitVec 32 := if g.toNat + 1 < 2 ^ 32 then g + 1#32 else 1#32

theorem nextGen_ne (g : BitVec 32) : nextGen g ≠ g ∧ nextGen g ≠ 0#32 := by
  unfold nextGen
  split
  · constructor <;> · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  · refine ⟨fun h => ?_, by decide⟩
    subst h; simp at *

/-- The cells of `lows` under those of the call's values. -/
def lowCells (top : BitVec 64) (lows vs : List (BitVec 32)) : SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 (top - BitVec.ofNat 64 (4 * (lows ++ vs).length)) lows

/-- The cells of both. -/
theorem lowCells_join (top : BitVec 64) (lows vs : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 (top - BitVec.ofNat 64 (4 * (lows ++ vs).length)) (lows ++ vs) =
      (lowCells top lows vs ∗ ConLecheX86.Prove.Store.pointsToWords32 (top - BitVec.ofNat 64 (4 * vs.length)) vs) := by
  rw [ConLecheX86.Prove.Store.pointsToWords32_append, lowCells]
  congr 2
  simp only [List.length_append]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The live slots of the generation `g` are true for `lows` and the call's values. -/
def TabFor {V : Tables2} (lows : List (BitVec 32)) (x : Args V) (st : Store) (g : BitVec 32) (ws : List (BitVec 64)) : Prop :=
  MemoInv Rest.none (arrOf (lows ++ x.vs)) (lows ++ x.vs).length st g ws ∧ StampsLe g ws

variable [XHost]

/-- **What the call asks of the walk table**: no stamp is above the generation (then the generation that it opens has no live slot); or the next generation's slots are true for
`lows ++ vs`, and the call's term is one that opens it. -/
def TabIn {V : Tables2} (lows : List (BitVec 32)) (x : Args V) (top : BitVec 64) (e : Nat) : Prop :=
  (lows = [] ∧ StampsLe x.gen x.ws) ∨
    (240 ≤ (markOf x.img.us e).toNat ∧ x.gen.toNat + 1 < 2 ^ 32 ∧ TabFor lows x x.st (x.gen + 1#32) x.ws ∧ (lows ++ x.vs).length < 2 ^ 16 ∧
      (∃ Al, ArgsDec x.st (arrOf (lows ++ x.vs)) Al) ∧ 4 * (lows ++ x.vs).length ≤ top.toNat ∧
      RdOK (top - BitVec.ofNat 64 (4 * (lows ++ x.vs).length)) (4 * (lows ++ x.vs).length))

omit [XHost] in
/-- **What became of the walk table.** -/
def TabOut {V : Tables2} (lows : List (BitVec 32)) (x : Args V) (e : Nat) (st' : Store) (gen' : BitVec 32) (ws' : List (BitVec 64)) : Prop :=
  (StampsLe x.gen x.ws → StampsLe gen' ws') ∧
    (Shut x.st x.args → (gen' = x.gen ∧ ws' = x.ws) ∨ (240 ≤ (markOf x.img.us e).toNat ∧ gen' = nextGen x.gen ∧ TabFor lows x st' gen' ws'))

omit [XHost] in
theorem TabOut.same {V : Tables2} (lows : List (BitVec 32)) (x : Args V) (e : Nat) (st' : Store) : TabOut lows x e st' x.gen x.ws := ⟨id, fun _ => .inl ⟨rfl, rfl⟩⟩

/-- **`rangeC` with what became of the walk table**; the cells of `lows` are the caller's to hold (in the frame). -/
def rangeT (V : Tables2) (dm dd : Nat) (lows : List (BitVec 32)) : Contract (Args V) :=
  { rangeC V dm dd with
    args := fun x t => StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ ArgsDec x.st x.args x.As ∧
      t.regs.rdx.toBitVec.toNat = x.vs.length ∧ 4 * x.vs.length ≤ t.regs.rsi.toBitVec.toNat ∧
      t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E ∧
      x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ TabIn lows x t.regs.rsi.toBitVec t.regs.rdi.toBitVec.toNat ∧
      48 + dm ≤ x.lim.toNat ∧ 32 ≤ dd ∧ 32 ≤ t.regs.rsp.toBitVec.toNat ∧
      (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat)
    post := fun x t s => ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ tp : BitVec 64, ∃∗ kk : BitVec 64,
      ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64), ∃∗ c' : BitVec 64,
      ⌜instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
          some (s.regs.rax.toBitVec.toNat, st') ∧
        StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
        ws'.length = aWords ∧ TabOut lows x t.regs.rdi.toBitVec.toNat st' gen' ws'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x tp kk gen' ws' c') }

theorem rangeT_pre (V : Tables2) (dm dd : Nat) (lows : List (BitVec 32)) (x : Args V) (t : MachineData) :
    (rangeT V dm dd lows).pre x t.noMem = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      V.cells t.regs.r14.toBitVec x.vi ∗ Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x x.top0 x.k0 x.gen x.ws x.c0) :=
  rfl

/-- `rng_ret` for `rangeT`. -/
theorem rng_retT {V : Tables2} {dm dd : Nat} {lows : List (BitVec 32)} {x : Args V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (tp kk : BitVec 64) (gen' : BitVec 32) (ws' : List (BitVec 64))
    (c' : BitVec 64) (hd : dd < 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
        some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ TabOut lows x t.regs.rdi.toBitVec.toNat st' gen' ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x tp kk gen' ws' c') ∗ R)) :
    (rangeT V dm dd lows).Outcome dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right tp (Entails.sepExists_right kk (Entails.sepExists_right gen'
      (Entails.sepExists_right ws' (Entails.sepExists_right c' (SepProp.pure_intro hres))))))))

/-- `rng_exh` for `rangeT`. -/
theorem rng_exhT {V : Tables2} {dm dd : Nat} {lows : List (BitVec 32)} {x : Args V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ SepProp.anyHeap ∗ R) :
    (rangeT V dm dd lows).Outcome dd x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := Or.inr ⟨⟨rfl, h14, h15, hdf, hkept⟩, hm⟩

/-- The entry's facts, at every cut. -/
def FactsT (V : Tables2) (dm dd : Nat) (lows : List (BitVec 32)) (x : Args V) (t : MachineData) : Prop :=
  t.df = false ∧ (rangeT V dm dd lows).args x t ∧ (rangeT V dm dd lows).acc x t ∧ StackOK dd t ∧
    RdOK t.regs.rsp.toBitVec 8 ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ dd < 2 ^ 64

/-- **The contract of `inst_rev_range_m` with the walk table**: `rangeT` with the cells of `lows`. -/
def rangeTC (V : Tables2) (dm dd : Nat) (lows : List (BitVec 32)) : Contract (Args V) :=
  { rangeT V dm dd lows with
    pre := fun x t => (rangeT V dm dd lows).pre x t ∗ lowCells t.regs.rsi.toBitVec lows x.vs
    post := fun x t s => (rangeT V dm dd lows).post x t s ∗ lowCells t.regs.rsi.toBitVec lows x.vs }

/-- `rng_exh` for `rangeTC`. -/
theorem rng_exhC {V : Tables2} {dm dd : Nat} {lows : List (BitVec 32)} {x : Args V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ SepProp.anyHeap ∗ R) :
    (rangeTC V dm dd lows).Outcome dd x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := Or.inr ⟨⟨rfl, h14, h15, hdf, hkept⟩, hm⟩

/-- An outcome of `rangeT` with the cells of `lows` in the frame is one of `rangeTC`. -/
theorem rangeTC_outcome {V : Tables2} {dm dd : Nat} {lows : List (BitVec 32)} {x : Args V} {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (h : (rangeT V dm dd lows).Outcome dd x (lowCells t.regs.rsi.toBitVec lows x.vs ∗ R) ra t st) : (rangeTC V dm dd lows).Outcome dd x R ra t st := by
  rcases h with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, hr⟩
    show _ ⊢ ((rangeT V dm dd lows).post x t.noMem _ ∗ lowCells t.regs.rsi.toBitVec lows x.vs) ∗ R
    rw [sepConj_assoc]; exact entails_refl _
  · refine Or.inr ⟨he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

/-- A region that ends in `P` ends in what `P` gives. -/
theorem region_mono {ι : Type} {C : Cuts ι} {P Q : MachineState → Prop} {i : ι} (h : ∀ st, P st → Q st) (hr : C.Region P i) : C.Region Q i :=
  fun s hp m hm => (hr s hp m hm).mono fun st hT => hT.imp (h st) id

/-- With no values beside the call's and no stamp above the generation: `rangeC`. -/
theorem rangeC_of_tab {V : Tables2} {dm dd : Nat} {entry : Int64} (h : (rangeTC V dm dd []).Meets dd entry) : (rangeC V dm dd).Meets dd entry := by
  refine h.refine fun x t m R ha hacc _ => ⟨x, SepProp.emp, ?_, ?_, hacc, fun s => ?_, fun _ h => h, fun _ _ h => h⟩
  · show _ ⊢ ((rangeC V dm dd).pre x t.noMem ∗ SepProp.emp) ∗ SepProp.emp
    rw [sepConj_emp, sepConj_emp]; exact entails_refl _
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := ha
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, .inl ⟨rfl, a10⟩, a11⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, a10, -⟩ := ha
    show ((rangeT V dm dd []).post x t.noMem s ∗ SepProp.emp) ∗ SepProp.emp ⊢ _
    rw [sepConj_emp, sepConj_emp]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' => Entails.sepExists_elim fun tp =>
      Entails.sepExists_elim fun kk => Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' => Entails.sepExists_elim fun c' => Entails.pure_left fun hq => ?_
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hq
    exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
      (Entails.sepExists_right tp (Entails.sepExists_right kk (Entails.sepExists_right gen'
        (Entails.sepExists_right ws' (Entails.sepExists_right c' (SepProp.pure_intro ⟨b1, b2, b3, b4, b5, b6, b7.1 a10⟩))))))))

/-! ## The walk of the opened generation -/

/-- What the walk of an opened generation is called on: the whole array. -/
structure Whole {V : Tables2} (lows : List (BitVec 32)) (x : Args V) (top : BitVec 64) : Prop where
  dec : ∃ Al, ArgsDec x.st (arrOf (lows ++ x.vs)) Al
  le : 4 * (lows ++ x.vs).length ≤ top.toNat
  rd : RdOK (top - BitVec.ofNat 64 (4 * (lows ++ x.vs).length)) (4 * (lows ++ x.vs).length)
  key : x.vs.length ≠ 0 → KOK (lows ++ x.vs).length x.vs.length

theorem TabIn.whole {V : Tables2} {lows : List (BitVec 32)} {x : Args V} {top : BitVec 64} {e : Nat} (h : TabIn lows x top e) (hd : ArgsDec x.st x.args x.As)
    (ht : 4 * x.vs.length ≤ top.toNat) (hr : RdOK (top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length)) : Whole lows x top := by
  rcases h with ⟨rfl, -⟩ | ⟨-, -, -, h16, hD, hT, hR⟩
  · exact ⟨⟨_, hd⟩, ht, hr, fun h0 => KOK.top (Nat.pos_of_ne_zero h0)⟩
  · exact ⟨hD, hT, hR, fun h0 => KOK.of_small (Nat.pos_of_ne_zero h0) (by simp only [List.length_append] at h16; omega)⟩

/-- A term under the size mark: the table has no stamp above the generation. -/
theorem TabIn.small {V : Tables2} {lows : List (BitVec 32)} {x : Args V} {top : BitVec 64} {e : Nat} (h : TabIn lows x top e) (hm : (markOf x.img.us e).toNat < 240) :
    StampsLe x.gen x.ws := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · omega

/-- **The next generation is opened, no carry**: its slots are true. -/
theorem TabIn.bump {V : Tables2} {lows : List (BitVec 32)} {x : Args V} {top : BitVec 64} {e : Nat} (h : TabIn lows x top e) (hnc : x.gen.toNat + 1 < 2 ^ 32) :
    TabFor lows x x.st (x.gen + 1#32) x.ws := by
  rcases h with ⟨-, h⟩ | ⟨-, -, h, -⟩
  · have hb := ConLecheX86.Prove.Walk.memo_bump h hnc
    exact ⟨hb.1 _ 0 (by decide), hb.2.1⟩
  · exact h

omit [XHost] in
theorem nextGen_of_lt {g : BitVec 32} (h : g.toNat + 1 < 2 ^ 32) : nextGen g = g + 1#32 := ite_eq_left h

omit [XHost] in
theorem nextGen_of_ge {g : BitVec 32} (h : ¬ g.toNat + 1 < 2 ^ 32) : nextGen g = 1#32 := ite_eq_right h

omit [XHost] in
/-- **The next generation is opened at the carry**: the table's stamps are cleared. -/
theorem tabFor_wrap {V : Tables2} (lows : List (BitVec 32)) (x : Args V) (hlen : x.ws.length = aWords) : TabFor lows x x.st 1#32 (ConLecheX86.Prove.Walk.clearStamps x.ws) := by
  have hwr := ConLecheX86.Prove.Walk.memo_wrap hlen
  exact ⟨hwr.1 _ 0 (by decide), hwr.2.1⟩

omit [XHost] in
/-- The walk over the whole array is the walk over the call's values. -/
theorem revGo_whole {V : Tables2} (lows : List (BitVec 32)) (x : Args V) (h : Handle) (d : Nat) (s : WS) :
    instRevGoF2 memoNever (arrOf (lows ++ x.vs)) (lows ++ x.vs).length x.vs.length h d s = instRevGoF2 memoNever x.args x.vs.length x.vs.length h d s := by
  have hs := SameTail.append (arrOf lows) x.args (n := x.vs.length) (by rw [x.size_args]; exact Nat.le_refl _) x.size_args.symm
  rw [size_arrOf] at hs
  rw [arrOf_append, List.length_append]
  exact revGo_tail hs _ (Nat.le_refl _) h d s

end ConLecheX86.F2.Prove.Walk.Range
