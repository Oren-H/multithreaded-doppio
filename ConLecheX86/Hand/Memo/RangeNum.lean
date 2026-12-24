import ConLecheX86.F2.Prove.Walk.WnMemo
import ConLecheX86.Hand.Memo.RangeTab

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Range
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.Range
open ConLecheX86.Hand.Kept.WkTab (WkOK WkAcc)
open ConLecheX86.F2.Prove.Walk.Wn (WkInv NumSt NumOK NumReady NInv NumCells NumGeom NumIn NumOut nextNum RArgs rangeWC Fits ShutAt Shut0 oWn wnWords)

/-- What a call knows of the counter beside its own values: the values under its own that the next number's slots speak of too, the counter's state, the bounds. -/
structure Gh where
  lows : List (BitVec 32)
  nst : NumSt
  b : Nat
  B : Nat

/-- The call's ghost values with the counter's. -/
def Gh.args {V : Tables2} (g : Gh) (x : Args V) : RArgs V := { toArgs := x, nst := g.nst, b := g.b, B := g.B }

/-- What becomes of the older table: no stamp is above its generation. -/
def TabOutN {V : Tables2} (_ : Gh) (x : Args V) (_ : Nat) (_ : Store) (gen' : BitVec 32) (ws' : List (BitVec 64)) : Prop := StampsLe x.gen x.ws → StampsLe gen' ws'

theorem TabOutN.same {V : Tables2} (g : Gh) (x : Args V) (e : Nat) (st' : Store) : TabOutN g x e st' x.gen x.ws := id

variable [XHost]

/-- **`rangeC` with what the call asks of the counter, and that the values which the root can name are shut.** -/
def rangeN (V : Tables2) (dm dd : Nat) (g : Gh) : Contract (Args V) :=
  { rangeC V dm dd with
    args := fun x t => StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ ArgsDec x.st x.args x.As ∧
      t.regs.rdx.toBitVec.toNat = x.vs.length ∧ 4 * x.vs.length ≤ t.regs.rsi.toBitVec.toNat ∧
      t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E ∧
      x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
      (StampsLe x.gen x.ws ∧ NumIn g.lows (g.args x) t.regs.rsi.toBitVec t.regs.rcx.toBitVec.toNat ∧ NumGeom t.regs.r14.toBitVec ∧
        (WrOK (t.regs.r14.toBitVec + oWn) (8 * wnWords) ∧ WkAcc t.regs.r14.toBitVec) ∧ ShutAt x t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat) ∧
      4816 + dm ≤ x.lim.toNat ∧ 32 ≤ dd ∧ 32 ≤ t.regs.rsp.toBitVec.toNat ∧
      (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 4096 → t.regs.rsp.toBitVec.toNat + 4816 + dm ≤ dd + x.lim.toNat)
    post := fun x t s => ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ tp : BitVec 64, ∃∗ kk : BitVec 64,
      ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64), ∃∗ c' : BitVec 64,
      ⌜instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
          some (s.regs.rax.toBitVec.toNat, st') ∧
        StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
        ws'.length = aWords ∧ TabOutN g x t.regs.rdi.toBitVec.toNat st' gen' ws'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x tp kk gen' ws' c') }

theorem rangeN_pre (V : Tables2) (dm dd : Nat) (g : Gh) (x : Args V) (t : MachineData) :
    (rangeN V dm dd g).pre x t.noMem = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      V.cells t.regs.r14.toBitVec x.vi ∗ Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x x.top0 x.k0 x.gen x.ws x.c0) :=
  rfl

/-- `rng_ret` for `rangeN`. -/
theorem rng_retN {V : Tables2} {dm dd : Nat} {g : Gh} {x : Args V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (tp kk : BitVec 64) (gen' : BitVec 32) (ws' : List (BitVec 64))
    (c' : BitVec 64) (hd : dd < 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
        some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ TabOutN g x t.regs.rdi.toBitVec.toNat st' gen' ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x tp kk gen' ws' c') ∗ R)) :
    (rangeN V dm dd g).Outcome dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right tp (Entails.sepExists_right kk (Entails.sepExists_right gen'
      (Entails.sepExists_right ws' (Entails.sepExists_right c' (SepProp.pure_intro hres))))))))

/-- `rng_exh` for `rangeN`. -/
theorem rng_exhN {V : Tables2} {dm dd : Nat} {g : Gh} {x : Args V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ SepProp.anyHeap ∗ R) :
    (rangeN V dm dd g).Outcome dd x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := Or.inr ⟨⟨rfl, h14, h15, hdf, hkept⟩, hm⟩

/-- The entry's facts, at every cut. -/
def FactsN (V : Tables2) (dm dd : Nat) (g : Gh) (x : Args V) (t : MachineData) : Prop :=
  t.df = false ∧ (rangeN V dm dd g).args x t ∧ (rangeN V dm dd g).acc x t ∧ StackOK dd t ∧
    RdOK t.regs.rsp.toBitVec 8 ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ dd < 2 ^ 64

/-- **The return of a call that opened a walk.** -/
theorem rangeWC_ret {V : Tables2} {en : BitVec 32} {dm dd : Nat} {g : Gh} {x : Args V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (tp kk : BitVec 64) (gen' : BitVec 32) (ws' : List (BitVec 64))
    (c' : BitVec 64) (nst' : NumSt) (hd : dd < 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
        some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ NumOut en g.lows (g.args x) t.regs.rdi.toBitVec.toNat st' nst')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x tp kk gen' ws' c') ∗ lowCells t.regs.rsi.toBitVec g.lows x.vs ∗ NumCells t.regs.r14.toBitVec nst') ∗ R)) :
    (rangeWC V dm dd g.lows en).Outcome dd (g.args x) R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right tp (Entails.sepExists_right kk (Entails.sepExists_right gen'
      (Entails.sepExists_right ws' (Entails.sepExists_right c' (Entails.sepExists_right nst' (SepProp.pure_intro hres)))))))))

/-- The frame of the regions that open no walk: the counter's cells, those of `lows`, the call's own. -/
def frameN {V : Tables2} (g : Gh) (x : Args V) (t : MachineData) (R : SepProp) : SepProp :=
  NumCells t.regs.r14.toBitVec g.nst ∗ (lowCells t.regs.rsi.toBitVec g.lows x.vs ∗ R)

/-- **A result with the counter untouched in the frame.** -/
theorem rangeWC_same {V : Tables2} {en : BitVec 32} {dm dd : Nat} {g : Gh} {x : Args V} {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (hg : StampsLe x.gen x.ws) (h : (rangeN V dm dd g).Outcome dd x (frameN g x t R) ra t st) : (rangeWC V dm dd g.lows en).Outcome dd (g.args x) R ra t st := by
  rcases h with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, hr⟩
    show (rangeN V dm dd g).post x t.noMem _ ∗ frameN g x t R ⊢ (rangeWC V dm dd g.lows en).post (g.args x) t.noMem _ ∗ R
    simp only [rangeN, frameN, sepExists_sepConj]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' => Entails.sepExists_elim fun tp =>
      Entails.sepExists_elim fun kk => Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' => Entails.sepExists_elim fun c' => ?_
    rw [sepConj_assoc]
    refine SepProp.pure_elim fun hp => ?_
    refine entails_trans (Q := (((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x tp kk gen' ws' c') ∗ lowCells t.regs.rsi.toBitVec g.lows x.vs ∗ NumCells t.regs.r14.toBitVec g.nst) ∗ R))
      (Entails.of_eq (by ac_rfl)) (sepConj_mono_left ?_)
    exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
      (Entails.sepExists_right tp (Entails.sepExists_right kk (Entails.sepExists_right gen'
        (Entails.sepExists_right ws' (Entails.sepExists_right c' (Entails.sepExists_right g.nst (SepProp.pure_intro
          ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2 hg, Or.inl rfl⟩)))))))))
  · refine Or.inr ⟨he, SepProp.Satisfies.mono ?_ hany⟩
    rw [frameN, ← sepConj_assoc, ← sepConj_assoc]
    exact sepConj_mono_left (entails_trans (sepConj_mono_left (entails_anyHeap _)) (entails_anyHeap _))

/-- `rng_exh` for `rangeWC`. -/
theorem rng_exhW {V : Tables2} {en : BitVec 32} {dm dd : Nat} {g : Gh} {x : Args V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ SepProp.anyHeap ∗ R) :
    (rangeWC V dm dd g.lows en).Outcome dd (g.args x) R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := Or.inr ⟨⟨rfl, h14, h15, hdf, hkept⟩, hm⟩

/-- **The opened walk's state**: the next number, whose slots are answers over the whole array. -/
def NumRun {V : Tables2} (g : Gh) (x : Args V) (c : NumSt) : Prop :=
  c.num = nextNum g.nst.num ∧ NumOK c ∧ 1 ≤ c.num ∧ c.old < c.num ∧
    NInv (arrOf (g.lows ++ x.vs)) (g.lows ++ x.vs).length g.B x.st c.num c.wn ∧
    WkInv Rest.none (arrOf (g.lows ++ x.vs)) (g.lows ++ x.vs).length g.B x.st c.num c.wk

omit [XHost] in
/-- The number stepped, no carry. -/
theorem numRun_step {V : Tables2} {g : Gh} {x : Args V} (h : NumReady (arrOf (g.lows ++ x.vs)) (g.lows ++ x.vs).length g.B x.st g.nst) (hN : g.nst.num + 1 < 2 ^ 16) :
    NumRun g x { g.nst with num := g.nst.num + 1 } :=
  ⟨(ite_eq_left hN).symm, (h.step hN).1, Nat.succ_le_succ (Nat.zero_le _), Nat.lt_succ_of_le h.old, (h.step hN).2, h.ownW hN⟩

omit [XHost] in
/-- The numbers used up: the table is empty, the number 1. -/
theorem numRun_clear {V : Tables2} {g : Gh} {x : Args V} {c : NumSt} {M : Nat} (hN : ¬ g.nst.num + 1 < 2 ^ 16) (hw : WkOK M c.wk)
    (ht : c.wk.turn.toNat + 1 < 2 ^ 32) : NumRun g x c.cleared := by
  refine ⟨(ite_eq_right hN).symm, ConLecheX86.F2.Prove.Walk.Wn.NumOK.cleared hw ht, Nat.le_refl _, Nat.zero_lt_one, ?_, ?_⟩
  · exact (ConLecheX86.F2.Prove.Walk.Wn.NFresh.clear 0).start (N := 0) (by decide)
  · exact WkInv.start (N := 0) (ConLecheX86.F2.Prove.Walk.Wn.wk_cleared hw ht 0) (by decide)

omit [XHost] in
/-- The number's word stepped: no carry. -/
theorem numW_succ {N : Nat} (h : N + 1 < 2 ^ 16) : ConLecheX86.F2.Prove.Walk.Wn.numW N + 65536#32 = ConLecheX86.F2.Prove.Walk.Wn.numW (N + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, ConLecheX86.F2.Prove.Walk.Wn.numW_toNat (by lia), ConLecheX86.F2.Prove.Walk.Wn.numW_toNat h]
  simp only [BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The number's word stepped from the last number: 0. -/
theorem numW_last {N : Nat} (h1 : N < 2 ^ 16) (h : ¬ N + 1 < 2 ^ 16) : ConLecheX86.F2.Prove.Walk.Wn.numW N + 65536#32 = ConLecheX86.F2.Prove.Walk.Wn.numW 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, ConLecheX86.F2.Prove.Walk.Wn.numW_toNat h1, ConLecheX86.F2.Prove.Walk.Wn.numW_toNat (by decide)]
  simp only [BitVec.toNat_ofNat]
  lia

end ConLecheX86.F2.Prove.Walk.Range
