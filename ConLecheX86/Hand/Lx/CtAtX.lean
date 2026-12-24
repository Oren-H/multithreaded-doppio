import ConLecheX86.Hand.Lx.IlpXOwn
import ConLecheX86.Hand.Lx.EnvFindP
import ConLecheX86.Hand.Kept.FrLx
import ConLecheX86.F2.Prove.F5c.CtFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc FuelCell CRecAt CRecOK)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC name_pos_nat)
open ConLecheX86.F2.Prove.Kept (ctyRead cvalRead halfGetC)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs NameOK)
open ConLecheX86.F2.Prove.F5c ConLecheX86.F2.Prove.F5c.CtAt
open ConLecheX86.Hand.Lx

namespace ConLecheX86.Hand.Lx.CtAtX
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c

/-- The ghost values of a call: `CtArgs`, LX's base and words. -/
structure CtArgsX (V : Tables2) extends CtArgs V where
  lxb : BitVec 64
  lxws : List (BitVec 64)

/-- The installed constants' level names at the call, by the name's handle. -/
def nmX {V : Tables2} (x : CtArgsX V) : Handle → Option (List Handle) := ConLecheX86.Hand.Kept.FrLx.nmOf x.env.base x.st

/-- LX's two clauses at LX's base: the memo's at the store `st`, the names' places at the call's constants. -/
def LxN {V : Tables2} (x : CtArgsX V) (st : Store) (ws : List (BitVec 64)) : Prop := LxOK st x.lxb ws ∧ NaOK (nmX x) x.lxb ws

/-- With no overlay entry the found constant's name, in `r11`, is one of the installed constants whose level names begin with the call's. -/
theorem lxName_of_find {V : Tables2} {x : LXArgs V} {st : Store} {img : StoreImg2} {env : EnvV} {e : EnvImg} {n : Nat} {c : CInfoH} {r : BitVec 64}
    (hok : StoreImgOK2 st img) (hrep : EnvRep st env img e) (h0 : e.n = 0) (hn : ∃ w, st.node? n = some (.n w)) (hf : env.findV st n = some c)
    (hr : r.toNat = n) (hnm : x.nmOf = ConLecheX86.Hand.Kept.FrLx.nmOf env.base st) (hks : x.L.ksL = c.cv.lps) (hle : x.n ≤ c.cv.lps.length) :
    LxName x r := by
  obtain ⟨w, hw⟩ := hn
  have hp := name_pos_nat hok hw
  refine ⟨fun h => ?_, c.cv.lps, ?_, hle, by rw [hks]⟩
  · rw [h] at hr; simp at hr; omega
  · have ho : env.ovl = [] := List.length_eq_zero_iff.mp (hrep.ovl_len.trans h0)
    unfold EnvV.findV at hf
    rw [ho] at hf
    simp only [List.find?_nil] at hf
    rw [hnm, hr]
    unfold ConLecheX86.Hand.Kept.FrLx.nmOf
    rw [ite_eq_left (by rw [hw]; rfl), hf]; rfl

/-- The memory of a call at `B` (`r15`), `S` (`r14`), stack pointer `r`: `CtMem` and LX's cells. -/
def CtMemX {V : Tables2} (x : CtArgsX V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img) (f : Nat)
    (gen : BitVec 32) (ws lxws : List (BitVec 64)) : SepProp :=
  CtMem x.toCtArgs B S r img vi f gen ws ∗ LxCells S x.lxb lxws

/-- What both contracts are handed besides `rdi = k` and the stack: `CtPre`, LX's clause at the ENV words below
ENV's top, LX's place. -/
def CtPreX {V : Tables2} (x : CtArgsX V) : Prop :=
  CtPre x.toCtArgs ∧ LxN x x.st x.lxws ∧ x.lxb.toNat + 8 * lxWordsN ≤ 2 ^ 64

variable [XHost]

/-- The access facts of a call: `CtAcc` and LX's. -/
def CtAccX {V : Tables2} (x : CtArgsX V) (t : MachineData) : Prop :=
  CtAcc x.toCtArgs t ∧ LxAcc t.regs.r14.toBitVec x.lxb

/-- The contract form of both (`o`, `read`, `pick` as in `CtPost`), with LX. -/
def ctAtCX (V : Tables2) (o : Nat) (read : List (BitVec 32) → Nat → Nat) (pick : CInfoH → Option Handle) :
    Contract (CtArgsX V) where
  pre x t := CtMemX x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.f x.gen x.ws x.lxws
  args x t := CtPreX x ∧ t.regs.rdi.toBitVec.toNat = x.k ∧
    (∀ c tm, x.env.findV x.st x.n = some c → pick c = some tm → (x.st.decodeE tm).isSome) ∧
    StackFit x.lo x.lim t.regs.rsp.toBitVec 80
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
    ∃∗ gen' : BitVec 32, ∃∗ f' : Nat, ∃∗ lxws' : List (BitVec 64),
    ⌜CtPost o read pick x.toCtArgs t.regs.r14.toBitVec s.regs.rax.toBitVec.toNat st' img' vi' ws' gen' f' ∧
      LxN x st' lxws'⌝ ∗
    CtMemX x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' f' gen' ws' lxws'
  ends _ t a s := GiveUpAt t a s
  acc x t := CtAccX x t

/-- **The kept type of the constant at `k`** in the arena: the word `kr_ctty_get` reads, but for the value 1, the mark "asked once, nothing kept" (`infer_body__raw`
writes it); 0 where nothing is kept. -/
def ctyHeld (us : List (BitVec 32)) (k : Nat) : Nat := if ctyRead us k ≤ 1 then 0 else ctyRead us k

omit [XHost] in
theorem ctyHeld_none {us : List (BitVec 32)} {k : Nat} (h : ctyRead us k ≤ 1) : ctyHeld us k = 0 := if_pos h

omit [XHost] in
theorem ctyHeld_some {us : List (BitVec 32)} {k : Nat} (h : 1 < ctyRead us k) : ctyHeld us k = ctyRead us k := if_neg (Nat.not_le.mpr h)

omit [XHost] in
/-- Nothing kept: the word is 0 or the mark. -/
theorem ctyHeld_eq_zero {us : List (BitVec 32)} {k : Nat} : ctyHeld us k = 0 ↔ ctyRead us k ≤ 1 := by
  unfold ctyHeld; split <;> omega

/-- **`const_ty_at`** with LX: the low half without the mark, any record, its type. -/
def ctyAtCX (V : Tables2) : Contract (CtArgsX V) := ctAtCX V 0 ctyHeld (fun c => some c.cv.type)

/-- **`const_val_at`** with LX: the high half, a definition's record, its value. -/
def cvalAtCX (V : Tables2) : Contract (CtArgsX V) := ctAtCX V 4 cvalRead ConLecheX86.Prove.F5c.CtAt.defnVal

/-- **What `const_ty_at` / `const_val_at` call**, as hypotheses: `CtCallees` with `env_find` at `envFindPC` and
`inst_lparams_x` at `ilpXC`. -/
structure CtCalleesX (V : Tables2) : Prop where
  ctyGet : (halfGetC false).Meets 0 (Kraken.Labels.label! "kr_ctty_get")
  cvalGet : (halfGetC true).Meets 0 (Kraken.Labels.label! "kr_ctval_get")
  find : ConLecheX86.Hand.Lx.EnvFindP.envFindPC.Meets 0 (Kraken.Labels.label! "env_find")
  ilp : (ilpXC V).Meets 0 (Kraken.Labels.label! "inst_lparams_x")
  ctyPut : (ConLecheX86.F2.Prove.Kept.CtPut.ctPutC 0).Meets 48 (Kraken.Labels.label! "kr_ctty_put")
  cvalPut : (ConLecheX86.F2.Prove.Kept.CtPut.ctPutC 4).Meets 48 (Kraken.Labels.label! "kr_ctval_put")

omit [XHost] in
/-- **LX's clause does not read the store's R set.** -/
def LxRes : Prop :=
  ∀ {st : Store} {lxb : BitVec 64} {ws : List (BitVec 64)} (R : Std.HashSet Handle),
    st.WF2 → LxOK st lxb ws → LxOK { st with res := R } lxb ws

/-! ## The contract's pieces, by `rfl` -/

theorem find_preP (x : ConLecheX86.F2.Prove.Env.FindArgs) (t : MachineData) :
    ConLecheX86.Hand.Lx.EnvFindP.envFindPC.pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      EnvCells t.regs.r14.toBitVec x.e ∗ FuelCell t.regs.r14.toBitVec x.f) := rfl

theorem find_postP (x : ConLecheX86.F2.Prove.Env.FindArgs) (t s : MachineData) :
    ConLecheX86.Hand.Lx.EnvFindP.envFindPC.post x t s = (∃∗ f' : Nat, ⌜f' ≤ x.f⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ EnvCells t.regs.r14.toBitVec x.e ∗
        FuelCell t.regs.r14.toBitVec f')) := rfl

/-! ## The outcomes -/

/-- **A return of `const_ty_at` / `const_val_at`** with LX: what the contract's outcome asks. -/
theorem ct_retX {V : Tables2} {o : Nat} {read : List (BitVec 32) → Nat → Nat} {pick : CInfoH → Option Handle}
    {x : CtArgsX V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (ws' : List (BitVec 64)) (gen' : BitVec 32) (f' : Nat)
    (lxws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : CtPost o read pick x.toCtArgs t.regs.r14.toBitVec st.regs.rax.toBitVec.toNat st' img' vi' ws' gen' f')
    (hlx : LxN x st' lxws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (CtMem x.toCtArgs t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' f' gen' ws' ∗
        (LxCells t.regs.r14.toBitVec x.lxb lxws' ∗ R))) :
    (ctAtCX V o read pick).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) ?_) hm
  rw [← sepConj_assoc]
  refine sepConj_mono_left ?_
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right ws' (Entails.sepExists_right gen' (Entails.sepExists_right f'
      (Entails.sepExists_right lxws' (SepProp.pure_intro ⟨hres, hlx⟩)))))))

/-- A give-up: the `ends` outcome. -/
theorem ct_exhX {V : Tables2} {o : Nat} {read : List (BitVec 32) → Nat → Nat} {pick : CInfoH → Option Handle}
    {x : CtArgsX V} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : ConLecheX86.Prove.Exit.GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (ctAtCX V o read pick).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, hkept⟩, hm⟩

/-- `ct_retX` with the area as its lower part, the callees' return cell, the pad and the two pushed words. -/
theorem ct_ret2X {V : Tables2} {o : Nat} {read : List (BitVec 32) → Nat → Nat} {pick : CInfoH → Option Handle}
    {x : CtArgsX V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (ws' : List (BitVec 64)) (gen' : BitVec 32) (f' : Nat)
    (lxws' : List (BitVec 64))
    (a b : BitVec 64) (hfit : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : CtPost o read pick x.toCtArgs t.regs.r14.toBitVec st.regs.rax.toBitVec.toNat st' img' vi' ws' gen' f')
    (hlx : LxN x st' lxws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        EnvCells t.regs.r14.toBitVec x.e ∗ FuelCell t.regs.r14.toBitVec f' ∗
        ((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.lit) ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec gen' x.wbase ws' ∗
        (StackCells x.lo (t.regs.rsp.toBitVec - 32#64) ∗ (memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
          (memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ a) ∗
            ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ b)))))) ∗ (LxCells t.regs.r14.toBitVec x.lxb lxws' ∗ R))) :
    (ctAtCX V o read pick).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ct_retX st' img' vi' ws' gen' f' lxws' hrsp hdf hsaved hkept hres hlx (Satisfies.mono ?_ hm)
  rw [Facts.ctMem_eq]
  exact sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (Facts.stack_close hfit a b)))))))))

theorem ct_ret3X {V : Tables2} {o : Nat} {read : List (BitVec 32) → Nat → Nat} {pick : CInfoH → Option Handle}
    {x : CtArgsX V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (ws' : List (BitVec 64)) (gen' : BitVec 32) (f' : Nat)
    (lxws' : List (BitVec 64))
    (b a c : BitVec 64) (XW rest : SepProp)
    (hb : t.regs.rsp.toBitVec = b + 24#64) (h56 : x.lo.toNat + 56 ≤ b.toNat) (hb24 : b.toNat + 24 < 2 ^ 64)
    (hsplit : EnvCells t.regs.r14.toBitVec x.e =
      XW ∗ (((t.regs.r14.toBitVec + 536#64) ↦₆₄ BitVec.ofNat 64 x.e.n) ∗ rest))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : CtPost o read pick x.toCtArgs t.regs.r14.toBitVec st.regs.rax.toBitVec.toNat st' img' vi' ws' gen' f')
    (hlx : LxN x st' lxws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ (V.cells t.regs.r14.toBitVec vi' ∗
        ((XW ∗ (((t.regs.r14.toBitVec + 536#64) ↦₆₄ BitVec.ofNat 64 x.e.n) ∗ rest)) ∗
        (FuelCell t.regs.r14.toBitVec f' ∗ (((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.lit) ∗
        (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ (WalkCells t.regs.r14.toBitVec gen' x.wbase ws' ∗
        (memRegion x.lo ((b - 8 - 32#64 - 16#64).toNat - x.lo.toNat) ∗ (memRegion (b - BitVec.ofNat 64 56) 56 ∗
          (memRegion b 8 ∗ (((b + 8#64) ↦₆₄ a) ∗ ((b + 16#64) ↦₆₄ c)))))))))))) ∗
        (LxCells t.regs.r14.toBitVec x.lxb lxws' ∗ R))) :
    (ctAtCX V o read pick).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ct_retX st' img' vi' ws' gen' f' lxws' hrsp hdf hsaved hkept hres hlx (Satisfies.mono ?_ hm)
  rw [Facts.ctMem_eq, hsplit, Facts.limit_eq, hb]
  exact sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (Facts.put_close h56 hb24 a c)))))))))

/-! ## The found record, and LX's names -/

omit [XHost] in
/-- A heap of a separating conjunction has the cell its left part has (`IotaRecA.phys_left`). -/
theorem ct_phys_left {P Q : SepProp} {h : Heap} {a : BitVec 64} {c : HeapCell} (hh : (P ∗ Q).holds h)
    (hP : ∀ h', P.holds h' → h'.phys a = some c) : h.phys a = some c := by
  obtain ⟨h1, h2, -, rfl, hp, -⟩ := hh
  show (h1.phys a).or (h2.phys a) = some c
  rw [hP h1 hp]; rfl

omit [XHost] in
/-- A 64-bit cell owns its first byte (`IotaRecA.phys_cell`). -/
theorem ct_phys_cell {a v : BitVec 64} {h : Heap} (hh : (a ↦₆₄ v).holds h) :
    h.phys (a + 0#64) = some (.rw (v.extractLsb' 0 8)) := by
  unfold pointsTo64 at hh
  refine ct_phys_left hh (fun h' hp => ?_)
  rw [show h' = Heap.singleton (a + 0#64) (v.extractLsb' 0 8) from hp]
  simp [Heap.singleton]

omit [XHost] in
/-- Two read-write cells of one address are not separate (`IotaRecA.no_two_cells`). -/
theorem ct_no_two_cells {a v w : BitVec 64} {P Q R : SepProp} {h : Heap}
    (hh : (((a ↦₆₄ v) ∗ P) ∗ (((a ↦₆₄ w) ∗ Q) ∗ R)).holds h) : False := by
  obtain ⟨h1, h2, hd, -, hp, hq⟩ := hh
  have e1 := ct_phys_left hp (fun h' hc => ct_phys_cell hc)
  have e2 := ct_phys_left hq (fun h' hq' => ct_phys_left hq' (fun h'' hc => ct_phys_cell hc))
  rcases hd.1 (a + 0#64) with h0 | h0 | ⟨b', h0, -⟩
  · rw [e1] at h0; cases h0
  · rw [e2] at h0; cases h0
  · rw [e1] at h0; cases h0

omit [XHost] in
theorem ct_envCells_two (S : BitVec 64) (e : EnvImg) :
    EnvCells S e = (e.eb ↦₆₄* e.ews) ∗ ((e.rb ↦₆₄* e.rws) ∗ (((S + 1248#64) ↦₆₄ e.eb) ∗
      ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws))) := by
  unfold EnvCells; ac_rfl

omit [XHost] in
theorem ct_eb_ne_rb {S : BitVec 64} {e : EnvImg} {F : SepProp} {m : DataMem} (hm : m ⊨ EnvCells S e ∗ F)
    (h1 : e.ews ≠ []) (h2 : e.rws ≠ []) : e.eb ≠ e.rb := by
  intro heq
  obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil h1
  obtain ⟨v, vs, hv⟩ := List.exists_cons_of_ne_nil h2
  obtain ⟨hh, hP, -⟩ := hm
  rw [ct_envCells_two, hw, hv, pointsToWords64_cons, pointsToWords64_cons, heq] at hP
  obtain ⟨h1', h2', -, -, hp, -⟩ := hP
  exact ct_no_two_cells hp

omit [XHost] in
/-- **The environment's cells out of a call's memory.** -/
theorem ct_sat_env {V : Tables2} {x : CtArgsX V} {B S r : BitVec 64} {img : StoreImg2} {vi : V.Img} {f : Nat}
    {gen : BitVec 32} {ws lxws : List (BitVec 64)} {A1 Rr : SepProp} {m : DataMem}
    (h : m ⊨ A1 ∗ (CtMemX x B S r img vi f gen ws lxws ∗ Rr)) :
    m ⊨ EnvCells S x.e ∗ anyHeap := by
  have e : A1 ∗ (CtMemX x B S r img vi f gen ws lxws ∗ Rr) =
      EnvCells S x.e ∗ (A1 ∗ (((StoreCells2 B S img ∗ V.cells S vi ∗ FuelCell S f ∗
        ((S + 704#64) ↦₆₄ x.lit) ∗ LimitCell S x.lim ∗ WalkCells S gen x.wbase ws ∗ StackCells x.lo r) ∗
        LxCells S x.lxb lxws) ∗ Rr)) := by
    rw [CtMemX, Facts.ctMem_eq]; ac_rfl
  rw [e] at h
  exact Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) h

/-- A `wpS` goal may assume its memory assertion of one memory. -/
theorem ct_wpS_mem_intro {p Q E s M} (h : ∀ m, M m → wpS p Q E s M) : wpS p Q E s M :=
  fun m hm => h m hm m hm

theorem crec_splitX {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    (S : BitVec 64) (hrep : EnvRep st V img e) (hacc : EnvAcc e) (h : CRecAt e c rax rdx) :
    ∃ (xb : BitVec 64) (xws : List (BitVec 64)) (xlim o : Nat) (rest : SepProp),
      rax = xb + BitVec.ofNat 64 o * 8#64 ∧ rdx = xb ∧ CRecOK xws xlim o c ∧ xlim ≤ xws.length ∧
      0 < xb.toNat ∧ xb.toNat + 8 * xws.length ≤ 2 ^ 64 ∧ RdOK xb (8 * xws.length) ∧
      EnvCells S e = (xb ↦₆₄* xws) ∗ (((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ rest) ∧
      (rdx = e.eb → (e.rws ≠ [] → e.eb ≠ e.rb) → xb = e.eb ∧ xws = e.ews ∧ xlim = e.et) := by
  obtain ⟨o, (⟨hra, hrd, hc⟩ | ⟨hra, hrd, hc⟩)⟩ := h
  · refine ⟨e.eb, e.ews, e.et, o,
      ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
        ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
        ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗ ((S + 1392#64) ↦₆₄ e.rb) ∗
        ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗
        (e.rb ↦₆₄* e.rws), ?_, hrd, hc, hrep.et_le, hrep.eb_geom.1, hrep.eb_geom.2, RdOK.of_wr hacc.1, ?_,
        fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    · rw [hra]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    · apply SepProp.Entails.antisymm <;> (simp only [EnvCells]; xent)
  · have hrws : e.rws ≠ [] := by
      intro h0; have := hc.1; have := hrep.rt_le; rw [h0] at this; simp at this; omega
    refine ⟨e.rb, e.rws, e.rt, o,
      ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
        ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
        ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗ ((S + 1392#64) ↦₆₄ e.rb) ∗
        ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗
        (e.mb ↦₆₄* e.mws), ?_, hrd, hc, hrep.rt_le, hrep.rb_geom.1, (Nat.le_of_lt hrep.rb_geom.2),
        RdOK.of_wr hacc.2.2.2, ?_, fun he hne => absurd (hrd.symm.trans he) (Ne.symm (hne hrws))⟩
    · rw [hra]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    · apply SepProp.Entails.antisymm <;> (simp only [EnvCells]; xent)

/-- The u32 cell before a list's first element is its count. -/
theorem u32Of_count (ws : List (BitVec 64)) (p : Nat) :
    u32Of ws (2 * p + 1 - 1) = ConLecheX86.Prove.Env.u32At ws p 0 := by
  unfold u32Of ConLecheX86.Prove.Env.u32At Store.fld
  rw [show 2 * p + 1 - 1 = 2 * p by omega, show 2 * p / 2 = p + 0 / 2 by omega,
    show 2 * p % 2 = 0 % 2 by omega]
  rfl

/-- A word list as its first `l` words and the rest. -/
theorem ct_words_append : ∀ (a : BitVec 64) (xs ys : List (BitVec 64)),
    (a ↦₆₄* (xs ++ ys)) = ((a ↦₆₄* xs) ∗ ((a + BitVec.ofNat 64 (8 * xs.length)) ↦₆₄* ys))
  | a, [], ys => by
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero]
    rw [show (a ↦₆₄* ([] : List (BitVec 64))) = emp from rfl, emp_sepConj]
  | a, x :: xs, ys => by
    rw [List.cons_append, pointsToWords64_cons, pointsToWords64_cons, ct_words_append (a + 8#64) xs ys,
      sepConj_assoc]
    congr 3
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]
    omega

/-- The words split at `l`. -/
theorem ct_words_split (a : BitVec 64) (ws : List (BitVec 64)) (l : Nat) (hl : l ≤ ws.length) :
    (a ↦₆₄* ws) = ((a ↦₆₄* ws.take l) ∗ ((a + BitVec.ofNat 64 (8 * l)) ↦₆₄* ws.drop l)) := by
  conv => lhs; rw [← List.take_append_drop l ws]
  rw [ct_words_append, List.length_take, Nat.min_eq_left hl]

omit [XHost] in
/-- A u32 cell of the first `l` words is the cell of the words. -/
theorem u32Of_take (ws : List (BitVec 64)) {l m : Nat} (h : m / 2 < l) : u32Of (ws.take l) m = u32Of ws m := by
  unfold u32Of
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

/-- After the put: LX's clause at the store the put leaves (`freshStore` changes only the R set). -/
theorem lx_after_put (hLR : LxRes) {o : Nat} {a : ConLecheX86.F2.Prove.Kept.CtPut.Args} {st' : Store}
    {img' : StoreImg2} {lxb : BitVec 64} {ws : List (BitVec 64)}
    (hp : ConLecheX86.F2.Prove.Kept.CtPut.Post o a st' img') (hwf : a.fx.st.WF2) (hlx : LxOK a.fx.st lxb ws) :
    LxOK st' lxb ws := by
  unfold ConLecheX86.F2.Prove.Kept.CtPut.Post at hp
  split at hp
  · obtain ⟨img1, hfs, -⟩ := hp
    rw [ConLecheX86.Prove.Kept.Fresh.freshStore_res hfs]
    exact hLR _ hwf hlx
  · rw [hp.1]; exact hlx

end ConLecheX86.Hand.Lx.CtAtX
