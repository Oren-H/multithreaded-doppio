import ConLecheX86.F2.Prove.Lvl.SubstMBase
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.F2.Prove.F5c (SubstArgs lvlSubstC)
open ConLecheX86.Prove.Store.MakerTail (call0_of_sat)

namespace ConLecheX86.F2.Prove.Lvl.SubstM

open ConLecheX86.F2.Prove.Lvl.Subst (substLW_noLP substLW_zero substLW_param substLW_succ substLW_max substLW_imax
  step_refl step_trans step_intern ext_refl old_u64 old_hdr decodeL_some_ext succ_kid max_kid imax_kid lnode_top lnode
  kid_lt kidHdr and512 tagY tagNe tag8 tagNe8 noLP_ne20 lo32 hi32 lo_half0 hi_half0 eq32 any_of split8 split16 split32
  split32s stack_down2 setW_ofNat)

/-! ## Opening a post with four witnesses -/

theorem sat_open4 {α β γ δ : Type} {A B F : SepProp} {φ : α → β → γ → δ → Prop} {C : α → β → γ → δ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F)) :
    ∃ a b c d, φ a b c d ∧ m ⊨ A ∗ B ∗ (C a b c d ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, d, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c d⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, d, hh.1, h, hh.2, hk⟩

variable [XHost]

theorem wpS_open4 {α β γ δ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → δ → Prop} {C : α → β → γ → δ → SepProp}
    (h : ∀ a b c d, φ a b c d → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c d ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, hφ, hm'⟩ := sat_open4 hm; h a b c d hφ m hm'

/-! ## The post, the returns, the give-ups -/

omit [XHost] in
theorem goPostM_intro {V : Tables2} {x : MArgs V} {S B r : BitVec 64} {rax : Nat} {st' : Store} {img' : StoreImg2}
    {vi' : V.Img} {ws' : List (BitVec 64)} (hφ : MPhi V x S rax st' img' vi' ws') :
    MCells V x.mb x.lim x.lo B S r img' vi' ws' ⊢ ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
      ∃∗ ws' : List (BitVec 64), ⌜MPhi V x S rax st' img' vi' ws'⌝ ∗ MCells V x.mb x.lim x.lo B S r img' vi' ws' := by
  refine entails_trans (pure_intro hφ) ?_
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right ws' (entails_refl _))))

/-- A give-up at `cl_exhausted`. -/
theorem out_exhM {V : Tables2} {m : Nat} {x : MArgs V} {R : SepProp} {ra : Int64} {t s : MachineData} {mm : DataMem}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : mm ⊨ anyHeap ∗ R) :
    (goBelowM V m).Outcome 0 x R ra t ⟨{ s with dmem := mm }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

/-- **A return of the walk** to `ra` from its entry frame. -/
theorem ret_goM {V : Tables2} {m : Nat} {x : MArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : MPhi V x t.regs.r14.toBitVec st.regs.rax.toBitVec.toNat st' img' vi' ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (MCells V x.mb x.lim x.lo t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' ws' ∗ R)) :
    (goBelowM V m).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
  rw [memRegion_zero, emp_sepConj]
  exact SepProp.Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (goPostM_intro hφ))) hm

/-- **The tail jump to a level maker** from the walk's entry frame. -/
theorem tail_goM {V : Tables2} {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {lab : Int64}
    (hmk : (mkVC2 V need model [2]).Meets 0 lab) {m : Nat} {x : MArgs V} {R : SepProp} {ra : Int64}
    {t s : MachineData} {st2 : Store} {img2 : StoreImg2} {vi2 : V.Img} {ws2 : List (BitVec 64)}
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hsp : s.regs.rsp = t.regs.rsp)
    (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hok : StoreImgOK2 st2 img2) (hV : V.ok st2 img2 vi2) (hneed : need st2 img2 s.noMem)
    (hacc : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img2 ∧ V.acc t.regs.r14.toBitVec vi2)
    (hstk : StackOK 0 s)
    (hconv : ∀ r st' img' vi', model st2 s.noMem = some (r, st') → StoreImgOK2 st' img' → V.ok st' img' vi' →
      V.acc t.regs.r14.toBitVec vi' → Grow2 img2 img' → Fresh02 img2 img' r 2 →
      MPhi V x t.regs.r14.toBitVec r st' img' vi' ws2)
    (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (MCells V x.mb x.lim x.lo t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img2 vi2 ws2 ∗ R)) :
    Runs lab s ((goBelowM V m).Outcome 0 x R ra t) := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hm' : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((mkVC2 V need model [2]).pre ⟨st2, img2, vi2⟩ s.noMem ∗
        ((x.mb ↦₆₄* ws2) ∗ LimitCell t.regs.r14.toBitVec x.lim ∗ StackCells x.lo t.regs.rsp.toBitVec ∗ R)) := by
    simp only [mkVC2, MCells] at hm ⊢
    rw [h14, h15]
    simp only [sepConj_emp, sepConj_assoc] at hm ⊢
    exact hm
  refine Contract.Meets.use hmk (x := ⟨st2, img2, vi2⟩) (call0_of_sat hal hdf hm') ⟨hok, hV, hneed⟩
    ⟨by simp only [MachineData.noMem]; rw [h14, h15]; exact hacc.1,
      by simp only [MachineData.noMem]; rw [h14]; exact hacc.2, trivial⟩ hstk ?_
  intro st hst
  refine Eventually.done _ ?_
  rcases hst with ⟨hpc, ⟨hrsp, hdf', hsv, hmem⟩, hk, -⟩ | ⟨he, hmem⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
    refine Or.inl ⟨hpc, ⟨by rw [hrsp, hsp], hdf', ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13,
      b5.trans h14, b6.trans h15⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hkept hk, trivial⟩
    rw [hsp] at hmem
    refine Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun m2 hm2 => Std.ExtHashMap.sep_mono (fun _ h => h) (fun m3 hm3 => ?_) hm2) hmem
    refine SepProp.Satisfies.mono ?_ hm3
    simp only [mkVC2, goBelowM, goMC, MachineData.noMem]
    rw [sepExists_sepConj]; refine sepExists_elim (fun st' => ?_)
    rw [sepExists_sepConj]; refine sepExists_elim (fun img' => ?_)
    rw [sepExists_sepConj]; refine sepExists_elim (fun vi' => ?_)
    rw [sepConj_assoc]; refine pure_elim (fun hφ => ?_)
    obtain ⟨p1, p2, p3, p4, p5, p6, -⟩ := hφ
    have p4' : V.acc t.regs.r14.toBitVec vi' := by rw [← h14]; exact p4
    refine entails_trans ?_ (sepConj_mono_left (goPostM_intro
      (hconv _ st' img' vi' p1 p2 p3 p4' p5 (p6 2 (List.mem_singleton_self _)))))
    simp only [MCells]
    rw [h14, h15]
    simp only [sepConj_emp, sepConj_assoc]
    exact entails_refl _
  · refine Or.inr ⟨?_, ?_⟩
    · obtain ⟨ha, -, e14, e15, edf, ek⟩ := he
      exact ⟨ha ▸ ConLecheX86.Prove.Exit.GiveUp.exhausted, e14.trans h14, e15.trans h15, edf,
        ConLecheX86.Prove.Exit.kept_trans hkept ek⟩
    · refine SepProp.Satisfies.mono ?_ hmem
      rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
      exact sepConj_mono_left (entails_anyHeap _)

/-! ## The cuts -/

inductive MCut (V : Tables2)
  | entry | param | succ | walk
  | mk (st : Store) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 64)) (u v : Nat)
  | put (st : Store) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 64))

/-- Past the guard (`rsp` = the entry's): the entry's facts, `hasLP h`, `lim ≤ rsp`. -/
def AtRegsM (V : Tables2) (nb : Nat) (x : MArgs V) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (goBelowM V nb).args x s ∧ (goBelowM V nb).acc x s ∧
  StackAt 0 s.regs.rsp.toBitVec ∧ x.st.hasLP x.h = true ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat

/-- A `max` or an `imax` node of `x.st`, as one constructor `f`. -/
inductive BinNode (st : Store) (h a b : Nat) : Bool → Prop
  | max : st.viewL? h = some (.max a b) → BinNode st h a b true
  | imax : st.viewL? h = some (.imax a b) → BinNode st h a b false

/-- The maker's model at a `max` (`true`) or an `imax` node. -/
def mkB (m : Bool) (st : Store) (u v : Handle) : Option (Handle × Store) :=
  if m then st.mkLMax2 u v else st.mkLIMax2 u v

/-- In the frame of the miss (`rsp` 24 below the entry's): the registers, the node in `r13`, the store reached from the
entry's by the two children's runs. -/
def InFrame (V : Tables2) (nb : Nat) (x : MArgs V) (t s : MachineData) (st : Store) (img : StoreImg2) (vi : V.Img)
    (ws : List (BitVec 64)) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
  s.regs.r12 = t.regs.r12 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ MStat V x ∧ t.regs.r12.toBitVec = x.mb ∧
  (goBelowM V nb).acc x t ∧ StackAt 0 t.regs.rsp.toBitVec ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ s.regs.r13.toBitVec.toNat = x.h ∧
  StoreImgOK2 st img ∧ V.ok st img vi ∧ V.acc t.regs.r14.toBitVec vi ∧ StoreStep2 x.st st x.img img ∧ x.st.Ext st ∧
  MemoM x.ks x.us st ws

/-- The memory in that frame. -/
def FrameMem (V : Tables2) (x : MArgs V) (R : SepProp) (ra : Int64) (t s : MachineData) (img : StoreImg2) (vi : V.Img)
    (ws : List (BitVec 64)) : SepProp :=
  ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ memRegion s.regs.rsp.toBitVec 4 ∗
    memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
    memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗
    StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img ∗ V.cells s.regs.r14.toBitVec vi ∗
    (s.regs.r12.toBitVec ↦₆₄* ws) ∗ LimitCell s.regs.r14.toBitVec x.lim ∗ R

def cutsM (V : Tables2) (nb : Nat) (x : MArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (MCut V) where
  lab | .entry => "lvl_subst_m_go" | .param => "lvl_subst_m_go__param" | .succ => "lvl_subst_m_go__succ"
      | .walk => "lvl_subst_m_go__walk" | .mk .. => "lvl_subst_m_go__mk" | .put .. => "lvl_subst_m_go__put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (goBelowM V nb).args x s ∧ (goBelowM V nb).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .param => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (goBelowM V nb).args x s ∧ (goBelowM V nb).acc x s ∧ StackAt 0 s.regs.rsp.toBitVec ∧
        x.st.hasLP x.h = true ∧ ∃ nm, x.st.viewL? x.h = some (.param nm) ∧ nm < x.h
    | .succ => fun s => AtRegsM V nb x t s ∧ ∃ a, x.st.viewL? x.h = some (.succ a)
    | .walk => fun s => AtRegsM V nb x t s ∧ ∃ m a b, BinNode x.st x.h a b m
    | .mk st img vi ws u v => fun s => InFrame V nb x t s st img vi ws ∧ s.regs.rdi.toBitVec.toNat = u ∧
        s.regs.rsi.toBitVec.toNat = v ∧ (st.decodeL u).isSome = true ∧ (st.decodeL v).isSome = true ∧
        ∃ m a b, BinNode x.st x.h a b m ∧ substLWF2 x.st x.ks x.us x.h = mkB m st u v
    | .put st img vi ws => fun s => InFrame V nb x t s st img vi ws ∧
        substLWF2 x.st x.ks x.us x.h = some (s.regs.rax.toBitVec.toNat, st) ∧
        (st.decodeL s.regs.rax.toBitVec.toNat).isSome = true
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goBelowM V nb).pre x t.noMem ∗ R))
    | .mk _ img vi ws _ _ => fun s => SepProp.Satisfies (FrameMem V x R ra t s img vi ws)
    | .put _ img vi ws => fun s => SepProp.Satisfies (FrameMem V x R ra t s img vi ws)
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((goBelowM V nb).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 5
    | .walk => fun _ => 4
    | .mk .. => fun _ => 3
    | .put .. => fun _ => 2
    | _ => fun _ => 1

omit [XHost] in
/-- The post when no maker is called: the store and the memo as they were. -/
theorem self_phiM {V : Tables2} {x : MArgs V} {S : BitVec 64} {r : Nat} (hs : MStat V x) (hVA : V.acc S x.vi)
    (hm : substLWF2 x.st x.ks x.us x.h = some (r, x.st)) (hd : (x.st.decodeL r).isSome = true) :
    MPhi V x S r x.st x.img x.vi x.ws :=
  ⟨hm, hs.ok, hs.tabs, hVA, step_refl _ _, ext_refl _, hd, hs.memo⟩

/-! ## Values the regions read -/

omit [XHost] in
/-- The tag byte widened (`movzbl`), against a constant. -/
theorem wide_ne {b : BitVec 8} {c : Nat} (hc : c < 256) (h : b ≠ BitVec.ofNat 8 c) :
    BitVec.setWidth 32 b ≠ BitVec.ofNat 32 c := by
  intro e
  apply h
  have := congrArg BitVec.toNat e
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
  have := b.isLt
  lia

omit [XHost] in
/-- The place of a node is one of the 256. -/
theorem place_lt (r : BitVec 64) : ((11400714819323198485#64 * r) >>> 56).toNat < 256 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := (11400714819323198485#64 * r).isLt
  lia

omit [XHost] in
theorem place_lt' (r : BitVec 64) : ((r * 11400714819323198485#64) >>> 56).toNat < 256 := by
  rw [BitVec.mul_comm]; exact place_lt r

omit [XHost] in
/-- `cmpl %edi, %ecx` between a memo word and the node. -/
theorem low_eq {w r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32)
    (he : BitVec.setWidth 32 w = BitVec.setWidth 32 r) : w.toNat % 2 ^ 32 = h := by
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_setWidth] at this
  lia

omit [XHost] in
theorem high_eq (w : BitVec 64) : (w >>> 32).toNat = w.toNat / 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! ## The entry -/

set_option maxHeartbeats 4000000 in
theorem r_entryM {k : Nat} (hk : XInfixAt codeG k) (V : Tables2) (nb : Nat)
    (x : MArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsM V nb x R ra t).Region ((goBelowM V nb).Outcome 0 x R ra t) .entry := by
  xenter hk
  have hpre0 := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hst, hbx, hbp, h12m, hdi⟩, hun⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hMw, hsa⟩, hstk⟩ := hpre
  have hok := hst.ok
  have hdh := hst.hdec
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hmb : s.regs.r12.toBitVec = x.mb := h12m
  simp only [goBelowM, goMC, MCells, StoreCells2, HotCells, LimitCell, StackCells, MachineData.noMem]
  rw [← h14, ← h15, ← hmb]
  xstep 2
  xstep 1
  · xend
    exact out_exhM (m := nb) h14 h15 hdf hkept (any_of (by xent) hm)
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    have hrr : RdOK s.regs.rsp.toBitVec 8 := by
      have := hstk.1; rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
      exact this
    have hn := ConLecheX86.Link.isSome_nodes_of_decodeL hdh
    obtain ⟨hhl, hh32⟩ := kid_lt hok hn
    have hdil : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
    have hbit : (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32).toNat.testBit 9 = x.st.hasLP x.h := by
      rw [hdi]
      have e := kidHdr hok hn
      simp only [hdrAt, BitVec.toNat_setWidth] at e
      rw [Nat.mod_eq_of_lt (by have := (x.img.us.getD x.h 0).isLt; lia)] at e
      exact e
    have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
      simp only [BitVec.toNat_setWidth]; lia
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hBw (fun hU => ?_)
    obtain ⟨rh0, ah0⟩ := hU.tag s.regs.rdi.toBitVec hdil
    obtain ⟨rh4, ah4⟩ := hU.unit0 s.regs.rdi.toBitVec hdil
    have hwl : x.ws.length = 256 := hst.memo.1
    have hpl := place_lt s.regs.rdi.toBitVec
    have hpl' := place_lt' s.regs.rdi.toBitVec
    have hMr : RdOK s.regs.r12.toBitVec (8 * x.ws.length) := by
      rw [hmb, hwl]; exact RdOK.of_wr hMw
    cases hlp : x.st.hasLP x.h
    ·
      have hz : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 = 0#32 := by
        rw [and512, hbit, hlp]; rfl
      have m20 := wide_ne (by decide) (noLP_ne20 hok hdi hdh hlp)
      xrun hk
      xend
      refine ret_goM (by show _ + _ = _; rw [hsp]) hdf hsaved hkept (self_phiM hst (h14 ▸ hVA) ?_ ?_) ?_
      · try dsimp only
        rw [hax]; exact substLW_noLP hlp
      · try dsimp only
        rw [hax]; exact hdh
      · simp only [MCells, StoreCells2, HotCells, LimitCell, StackCells]
        rw [← h14, ← h15]
        rw [hsp] at hm
        first | xsep hm | (rw [← hmb]; xsep hm)
    · have hz : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 = 512#32 := by
        rw [and512, hbit, hlp]; rfl
      have hz' : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 ≠ 0#32 := by
        rw [hz]; decide
      have har := hok.arena
      have hAt : AtRegsM V nb x t s :=
        ⟨hsp, hsaved, hdf, hkept, hal, hpre0.2.2.2.2.2.1, hpre0.2.2.2.2.2.2.1, hstk, hlp, hg⟩
      obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hdh
      have hUp := ConLecheX86.Link.hasLP_specL hok.wf2.toWF hU
      rw [hlp] at hUp
      rcases U with _ | u1 | ⟨u1, u2⟩ | ⟨u1, u2⟩ | p
      · simp [Level.hasParam] at hUp
      ·
        obtain ⟨a, hv, -, -⟩ := decodeL_inv hU
        obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
        simp only [tagOf] at htag
        have hX := tagY (ws := x.img.us) (i := s.regs.rdi.toBitVec.toNat) (c := 17) (by rw [hdi]; exact htag)
        have m20 := tagNe hX 20
        xrun hk
        xcut .succ
        · exact ⟨hAt, a, hv⟩
        · simp only [goBelowM, goMC, MCells, StoreCells2, HotCells, LimitCell, StackCells, MachineData.noMem]
          rw [← h14, ← h15, ← hmb]
          xsep hm
      ·
        obtain ⟨a, b, hv, ha, hb, -, -⟩ := decodeL_inv hU
        obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
        simp only [tagOf] at htag
        have hX := tagY (ws := x.img.us) (i := s.regs.rdi.toBitVec.toNat) (c := 18) (by rw [hdi]; exact htag)
        have m20 := tagNe hX 20; have m17 := tagNe hX 17
        have h0 : x.h ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (max_kid hdh hv).1)
        xrun hk
        ·
          xcut .walk
          · exact ⟨hAt, true, a, b, .max hv⟩
          · simp only [goBelowM, goMC, MCells, StoreCells2, HotCells, LimitCell, StackCells, MachineData.noMem]
            rw [← h14, ← h15, ← hmb]
            xsep hm
        ·
          have hw : BitVec.setWidth 32 (x.ws.getD ((11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 56).toNat 0#64) =
              BitVec.setWidth 32 s.regs.rdi.toBitVec := by
            first | assumption | (rw [BitVec.mul_comm]; assumption)
          have hlo := low_eq hdi hh32 hw
          obtain ⟨-, h2, h3⟩ := hst.memo.2 _ hpl (by rw [hlo]; exact h0)
          rw [hlo] at h2
          xend
          refine ret_goM (by show _ + _ = _; rw [hsp]) hdf hsaved hkept (self_phiM hst (h14 ▸ hVA) ?_ ?_) ?_
          · try dsimp only
            first | rw [high_eq] | rw [BitVec.mul_comm, high_eq]
            exact h2
          · try dsimp only
            first | rw [high_eq] | rw [BitVec.mul_comm, high_eq]
            exact h3
          · simp only [MCells, StoreCells2, HotCells, LimitCell, StackCells]
            rw [← h14, ← h15]
            rw [hsp] at hm
            first | xsep hm | (rw [← hmb]; xsep hm)
      ·
        obtain ⟨a, b, hv, ha, hb, -, -⟩ := decodeL_inv hU
        obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
        simp only [tagOf] at htag
        have hX := tagY (ws := x.img.us) (i := s.regs.rdi.toBitVec.toNat) (c := 19) (by rw [hdi]; exact htag)
        have m20 := tagNe hX 20; have m17 := tagNe hX 17
        have h0 : x.h ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (imax_kid hdh hv).1)
        xrun hk
        ·
          xcut .walk
          · exact ⟨hAt, false, a, b, .imax hv⟩
          · simp only [goBelowM, goMC, MCells, StoreCells2, HotCells, LimitCell, StackCells, MachineData.noMem]
            rw [← h14, ← h15, ← hmb]
            xsep hm
        ·
          have hw : BitVec.setWidth 32 (x.ws.getD ((11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 56).toNat 0#64) =
              BitVec.setWidth 32 s.regs.rdi.toBitVec := by
            first | assumption | (rw [BitVec.mul_comm]; assumption)
          have hlo := low_eq hdi hh32 hw
          obtain ⟨-, h2, h3⟩ := hst.memo.2 _ hpl (by rw [hlo]; exact h0)
          rw [hlo] at h2
          xend
          refine ret_goM (by show _ + _ = _; rw [hsp]) hdf hsaved hkept (self_phiM hst (h14 ▸ hVA) ?_ ?_) ?_
          · try dsimp only
            first | rw [high_eq] | rw [BitVec.mul_comm, high_eq]
            exact h2
          · try dsimp only
            first | rw [high_eq] | rw [BitVec.mul_comm, high_eq]
            exact h3
          · simp only [MCells, StoreCells2, HotCells, LimitCell, StackCells]
            rw [← h14, ← h15]
            rw [hsp] at hm
            first | xsep hm | (rw [← hmb]; xsep hm)
      ·
        obtain ⟨nh, hv, hlt, -⟩ := decodeL_inv hU
        obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
        simp only [tagOf] at htag
        have hX := tagY (ws := x.img.us) (i := s.regs.rdi.toBitVec.toNat) (c := 20) (by rw [hdi]; exact htag)
        xrun hk
        xcut .param
        · exact ⟨hsp, hsaved, hdf, hkept, hpre0.2.2.2.2.2.1, hpre0.2.2.2.2.2.2.1, hstk, hlp, nh, hv, hlt⟩
        · simp only [goBelowM, goMC, MCells, StoreCells2, HotCells, LimitCell, StackCells, MachineData.noMem]
          rw [← h14, ← h15, ← hmb]
          xsep hm

/-! ## A parameter -/

set_option maxHeartbeats 4000000 in
theorem r_paramM {k : Nat} (hk : XInfixAt codeG k) (V : Tables2) (nb : Nat)
    (x : MArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsM V nb x R ra t).Region ((goBelowM V nb).Outcome 0 x R ra t) .param := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨⟨hst, hbx, hbp, h12m, hdi⟩, hun⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hMw, hsa⟩, hstk, hlp, nm, hv, hlt⟩ := hpre
  have hok := hst.ok
  have hdh := hst.hdec
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hmb : s.regs.r12.toBitVec = x.mb := h12m
  have hn := ConLecheX86.Link.isSome_nodes_of_decodeL hdh
  obtain ⟨hhl, hh32⟩ := kid_lt hok hn
  obtain ⟨hlen, -, hfo⟩ := lnode hok.wf2 hok.arena hv
  simp only [FieldsOK2] at hfo
  have hdil : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by lia
  have hnm : nm < 2 ^ 32 := Nat.lt_trans hlt hh32
  have hp32 := hst.p32
  have hz32 := hst.z32
  have hcell := lo32 hdi hfo hnm (by decide)
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1; rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  simp only [goBelowM, goMC, MCells, StoreCells2, HotCells, LimitCell, StackCells, MachineData.noMem]
  rw [← h14, ← h15, ← hmb]
  xrun hk
  ·
    have he : nm = x.p := by
      have hb : BitVec.setWidth 32 s.regs.rbx.toBitVec = x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 := by
        assumption
      rw [hcell] at hb
      exact ((eq32 hbx hp32 hnm).mp hb).symm
    have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat = x.z := by
      simp only [BitVec.toNat_setWidth]; lia
    xend
    refine ret_goM (by show _ + _ = _; rw [hsp]) hdf hsaved hkept (self_phiM hst (h14 ▸ hVA) ?_ ?_) ?_
    · try dsimp only
      rw [hax, substLW_param hlp hv, hst.one nm, if_pos he]; rfl
    · try dsimp only
      rw [hax]; exact hst.zdec
    · simp only [MCells, StoreCells2, HotCells, LimitCell, StackCells]
      rw [← h14, ← h15]
      rw [hsp] at hm
      first | xsep hm | (rw [← hmb]; xsep hm)
  ·
    have hne : nm ≠ x.p := by
      intro e
      have hb : (BitVec.setWidth 32 s.regs.rbx.toBitVec == x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = false := by
        assumption
      rw [hcell, (eq32 hbx hp32 hnm).mpr e.symm] at hb
      simp at hb
    have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
      simp only [BitVec.toNat_setWidth]; lia
    xend
    refine ret_goM (by show _ + _ = _; rw [hsp]) hdf hsaved hkept (self_phiM hst (h14 ▸ hVA) ?_ ?_) ?_
    · try dsimp only
      rw [hax, substLW_param hlp hv, hst.one nm, if_neg hne]; rfl
    · try dsimp only
      rw [hax]; exact hdh
    · simp only [MCells, StoreCells2, HotCells, LimitCell, StackCells]
      rw [← h14, ← h15]
      rw [hsp] at hm
      first | xsep hm | (rw [← hmb]; xsep hm)

/-! ## The facts of a child's call -/

omit [XHost] in
/-- The static facts at a child, from the same store. -/
theorem MStat.kid {V : Tables2} {x : MArgs V} (hs : MStat V x) {a : Nat} (ha : (x.st.decodeL a).isSome = true) :
    MStat V ⟨x.st, x.img, x.vi, x.ks, x.us, x.p, x.z, x.mb, x.ws, x.lim, x.lo, a⟩ :=
  ⟨hs.ok, hs.tabs, hs.lv, hs.one, hs.p32, hs.z32, hs.zdec, hs.memo, ha, hs.room⟩

omit [XHost] in
/-- The static facts at a child, from a store that a run has reached. -/
theorem MStat.next {V : Tables2} {x : MArgs V} (hs : MStat V x) {st1 : Store} {img1 : StoreImg2} {vi1 : V.Img}
    {ws1 : List (BitVec 64)} {b : Nat} (hok : StoreImgOK2 st1 img1) (hV : V.ok st1 img1 vi1) (hx : x.st.Ext st1)
    (hm : MemoM x.ks x.us st1 ws1) (hb : (st1.decodeL b).isSome = true) :
    MStat V ⟨st1, img1, vi1, x.ks, x.us, x.p, x.z, x.mb, ws1, x.lim, x.lo, b⟩ :=
  ⟨hok, hV, ConLecheX86.Prove.F5c.lvOK_ext hx hs.lv, hs.one, hs.p32, hs.z32, decodeL_some_ext hx hs.zdec, hm, hb,
    hs.room⟩

omit [XHost] in
/-- A `max` or an `imax` node: its children are smaller and decode; its tag; its word. -/
theorem binFacts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h a b : Nat} {m : Bool}
    (hb : BinNode st h a b m) (hd : (st.decodeL h).isSome = true) :
    a < h ∧ b < h ∧ (st.decodeL a).isSome = true ∧ (st.decodeL b).isSome = true ∧ h + 6 ≤ img.top ∧
      fld (hdrAt img.us h) 0 8 = (if m then 18 else 19) ∧ u64At img.us (h + 2) = pack a b := by
  cases hb with
  | max hv =>
    obtain ⟨h1, h2, h3, h4⟩ := max_kid hd hv
    obtain ⟨-, htag, hfo⟩ := lnode hok.wf2 hok.arena hv
    exact ⟨h1, h2, h3, h4, lnode_top hok hv, htag, hfo⟩
  | imax hv =>
    obtain ⟨h1, h2, h3, h4⟩ := imax_kid hd hv
    obtain ⟨-, htag, hfo⟩ := lnode hok.wf2 hok.arena hv
    exact ⟨h1, h2, h3, h4, lnode_top hok hv, htag, hfo⟩

omit [XHost] in
/-- The model's run at the node from its children's runs. -/
theorem bin_run {st st1 st2 : Store} {ks us : List Handle} {h a b u v : Nat} {m : Bool} (hb : BinNode st h a b m)
    (hlp : st.hasLP h = true) (ha : a < h) (hbh : b < h) (h1 : substLWF2 st ks us a = some (u, st1))
    (h2 : substLWF2 st1 ks us b = some (v, st2)) : substLWF2 st ks us h = mkB m st2 u v := by
  cases hb with
  | max hv => rw [substLW_max hlp hv ha hbh h1 h2]; rfl
  | imax hv => rw [substLW_imax hlp hv ha hbh h1 h2]; rfl

omit [XHost] in
/-- Both children unchanged: the maker's model finds the node itself. -/
theorem bin_hit {st st2 : Store} {h a b : Nat} {m : Bool} (hb : BinNode st h a b m) (hwf : st2.WF)
    (hx : st.Ext st2) : mkB m st2 a b = some (h, st2) := by
  cases hb with
  | max hv => exact intern2_hit hwf (node?_of_viewL (hx.viewL? hv))
  | imax hv => exact intern2_hit hwf (node?_of_viewL (hx.viewL? hv))

/-! ## A `succ` node -/

set_option maxHeartbeats 4000000 in
theorem r_succM {k : Nat} (hk : XInfixAt codeG k) (V : Tables2) (nb : Nat)
    (hrec : (goBelowM V nb).Meets 0 (Kraken.Labels.label! "lvl_subst_m_go"))
    (hmk : (mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (x : MArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsM V (nb + 1) x R ra t).Region ((goBelowM V (nb + 1)).Outcome 0 x R ra t) .succ := by
  xenter hk
  obtain ⟨hAt, u, hv⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hst, hbx, hbp, h12m, hdi⟩, hun⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hMw, hsa⟩, hstk, hlp, hg⟩ := id hAt
  have hok := hst.ok
  have hdh := hst.hdec
  have hlim := hst.room
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hmb : s.regs.r12.toBitVec = x.mb := h12m
  obtain ⟨hult, hdu⟩ := succ_kid hdh hv
  have hnn := ConLecheX86.Link.isSome_nodes_of_decodeL hdh
  obtain ⟨hhl, hh32⟩ := kid_lt hok hnn
  obtain ⟨hlen3, htag, hfo⟩ := lnode hok.wf2 hok.arena hv
  simp only [FieldsOK2] at hfo
  have htop3 := lnode_top hok hv
  have hu32 : u < 2 ^ 32 := Nat.lt_trans hult hh32
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hBw
  have hr15 : s.regs.r15.toBitVec.toNat < 2 ^ 64 := s.regs.r15.toBitVec.isLt
  have hlenw := hok.arena.len
  have htopw := hok.wf.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hdil : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by lia
  have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
    simp only [BitVec.toNat_setWidth]; lia
  have hspN : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat := by rw [hsp]
  obtain ⟨hsa16, hstk16, e16⟩ :=
    stack_down2 (m := 8) (n := 8) hsa (by lia) (by lia) (by lia)
  obtain ⟨hrdF, hwrF⟩ := StackArea.guard (slack := 32) hsa (by lia)
  simp only [goBelowM, goMC, MCells, StoreCells2, HotCells, LimitCell, StackCells, MachineData.noMem]
  rw [← h14, ← h15, ← hsp]
  rw [split16 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)]
  have hmk' : (mkVC2 V (fun st _ t => (st.decodeL t.regs.rdi.toBitVec.toNat).isSome)
      (fun st t => st.mkLSucc2 t.regs.rdi.toBitVec.toNat) [2]).Meets 0
      (Kraken.Labels.label! "st_mk_lsucc") := hmk
  xrun hk
  xcallHe hrec with (⟨x.st, x.img, x.vi, x.ks, x.us, x.p, x.z, x.mb, x.ws, x.lim, x.lo, u⟩ : MArgs V) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [goBelowM, goMC, MCells, StoreCells2, HotCells, LimitCell, StackCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]
    first | xent | xentU
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [goBelowM, goMC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hst.kid hdu, hbx, hbp, h12m, lo_half0 hdi hfo hu32 (by decide)⟩, by lia⟩
  case hacc =>
    simp only [goBelowM, goMC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hMw, hsa16⟩
  case hstk => exact hstk16
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      any_of (by xent) hm'⟩))
  case hret =>
    intro s' hres
    simp only [goBelowM, goMC]
    refine wpS_open4 (fun st1 img1 vi1 ws1 hφ => ?_)
    obtain ⟨hmo, hok1, hV1, hVA1, hstep1, hext1, hdec1, hme1⟩ := hφ
    simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmo hVA1 hdec1
    have hlen1 : img1.us.length = x.img.us.length := hstep1.1.len
    have hfo1 : u64At img1.us (x.h + 2) = pack u 0 := by
      rw [old_u64 hstep1.1 (show x.h + 2 + 2 ≤ x.img.top by lia)]; exact hfo
    have hrb1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hrb
    have hdil1 : x.h + 3 < img1.us.length := by lia
    have hr32 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 :=
      (kid_lt hok1 (ConLecheX86.Link.isSome_nodes_of_decodeL hdec1)).2
    have hcmp : img1.us.getD
        ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2) 0#32 =
        BitVec.ofNat 32 u := lo32 hax hfo1 hu32 (by decide)
    have hwidth : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat =
        s'.regs.rax.toBitVec.toNat := by simp only [BitVec.toNat_setWidth]; lia
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom ⟨hS4, hBw, hTA, hTL, hTP⟩ hstep1.1.len hstep1.1.tabs hstep1.1.keep
    simp only [MCells, StoreCells2, HotCells, LimitCell, StackCells]
    xrun hk
    all_goals (first
      | xacc
      |
        (rename_i hb
         rw [hcmp] at hb
         have hru : s'.regs.rax.toBitVec.toNat = u := (eq32 rfl hr32 hu32).mp hb
         have hhit : st1.mkLSucc2 s'.regs.rax.toBitVec.toNat = some (x.h, st1) := by
           rw [hru]
           exact intern2_hit hok1.wf (node?_of_viewL (hext1.viewL? hv))
         xend
         refine ret_goM (by first
             | (rw [hsp, BitVec.sub_add_cancel])
             | (rw [BitVec.sub_add_cancel, hsp])
             | (show _ + _ = _; rw [hsp])
             | (rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) rfl hsaved hkept
           ⟨?_, hok1, hV1, h14 ▸ hVA1, hstep1, hext1, ?_, hme1⟩ ?_
         · try dsimp only
           first
             | (rw [hax, substLW_succ hlp hv hult hmo]; exact hhit)
             | (rw [substLW_succ hlp hv hult hmo, hhit]
                congr 2
                simp only [BitVec.toNat_setWidth]; lia)
         · try dsimp only
           first
             | (rw [hax]; exact decodeL_some_ext hext1 hdh)
             | (rw [show _ = x.h from hax]; exact decodeL_some_ext hext1 hdh)
         · simp only [MCells, StoreCells2, HotCells, LimitCell, StackCells]
           rw [← h14, ← h15]
           try rw [hsp] at hm
           rw [split16 (lo := x.lo) (r := t.regs.rsp.toBitVec) (by lia)]
           xsep hm)
      |
        (refine exit_runs (fun m hm => Runs.mono ?_ (fun st hst => Or.inl hst))
         refine tail_goM (V := V) (x := x) (m := nb + 1) (ws2 := ws1) hmk' ?_
           (by first | rfl | exact hdf | assumption)
           (by first
             | (rw [hsp, BitVec.sub_add_cancel])
             | (rw [BitVec.sub_add_cancel, hsp])
             | (rw [hsp])) hsaved hkept
           hok1 hV1 ?_ ⟨by rw [← h14, ← h15]; exact hsa1, by rw [← h14]; exact hVA1⟩ ?_ ?_ ?_
         · first
             | exact hal
             | (rw [BitVec.sub_add_cancel]; exact hal)
             | (show (s.regs.rsp.toBitVec - 8#64 + 8#64).toNat % 16 = 8
                rw [BitVec.sub_add_cancel]; exact hal)
         · first
             | (show (st1.decodeL _).isSome = true; rw [hwidth]; exact hdec1)
             | (simp only [hwidth]; exact hdec1)
         · first
             | exact hstk
             | (show StackAt 0 (s.regs.rsp.toBitVec - 8#64 + 8#64)
                rw [BitVec.sub_add_cancel]; exact hstk)
             | (simp only [StackOK, BitVec.sub_add_cancel]; exact hstk)
         · intro r2 st2 img2 vi2 hmk2 hok2 hV2 hVA2 hgr2 hf2
           first | rw [hwidth] at hmk2 | simp only [hwidth] at hmk2
           obtain ⟨U1, hU1⟩ := Option.isSome_iff_exists.mp hdec1
           obtain ⟨-, hx2, hd2⟩ := ConLecheX86.Link.mkLSucc2_spec hok1.wf hU1 hmk2
           have hi2 : st1.intern2 (.l (.succ s'.regs.rax.toBitVec.toNat)) = some (r2, st2) := hmk2
           have hk2 : st1.KidsOK (.l (.succ s'.regs.rax.toBitVec.toNat)) := by
             simp only [KidsOK, hU1, Option.isSome_some]
           refine ⟨?_, hok2, hV2, hVA2, ?_, ConLecheX86.Model.Store.Ext.trans hext1 hx2, ?_, ?_⟩
           · rw [substLW_succ hlp hv hult hmo]; exact hmk2
           · exact step_trans hstep1 (step_intern hok1 hi2 hgr2 hf2 hk2) hok1 hx2 hext1
           · rw [hd2]; rfl
           · exact memoM_ext hok1.wf2 (ConLecheX86.Prove.F5c.lvOK_ext hext1 hst.lv) hx2 hok2.wf2 hme1
         · simp only [MCells, StoreCells2, HotCells, LimitCell, StackCells]
           try rw [hsp]
           rw [← h14, ← h15]
           try rw [hsp] at hm
           rw [split16 (lo := x.lo) (r := t.regs.rsp.toBitVec) (by lia)]
           xsep hm))

/-! ## A `max` or an `imax` node: the miss -/

omit [XHost] in
theorem sub24_24 (r : BitVec 64) : r - 24#64 + 24#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub24_16 (r : BitVec 64) : r - 24#64 + 16#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub24_8 (r : BitVec 64) : r - 24#64 + 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub24_4 (r : BitVec 64) : r - 24#64 + 4#64 = r - 20#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub24_m8 (r : BitVec 64) : r - 24#64 - 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

set_option maxHeartbeats 4000000 in
theorem r_walkM {k : Nat} (hk : XInfixAt codeG k) (V : Tables2) (nb : Nat)
    (hrec : (goBelowM V nb).Meets 0 (Kraken.Labels.label! "lvl_subst_m_go"))
    (x : MArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsM V (nb + 1) x R ra t).Region ((goBelowM V (nb + 1)).Outcome 0 x R ra t) .walk := by
  xenter hk
  obtain ⟨hAt, m, a, b, hbin⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hst, hbx, hbp, h12m, hdi⟩, hun⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hMw, hsa⟩, hstk, hlp, hg⟩ := id hAt
  have hok := hst.ok
  have hdh := hst.hdec
  have hlim := hst.room
  obtain ⟨hbxs, hbps, h12s, h13s, h14, h15⟩ := id hsaved
  have hmb : s.regs.r12.toBitVec = x.mb := h12m
  have hmbt : t.regs.r12.toBitVec = x.mb := by rw [← h12s]; exact h12m
  have haccT : (goBelowM V (nb + 1)).acc x t := by
    simp only [goBelowM, goMC]
    rw [← h14, ← h15, ← hsp]
    exact ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hMw, hsa⟩
  have halT : t.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [← hsp]; exact hal
  have hstkT : StackAt 0 t.regs.rsp.toBitVec := by rw [← hsp]; exact hstk
  have hgT : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by rw [← hsp]; exact hg
  obtain ⟨halt, hblt, hda, hdb, htop3, htag, hfo⟩ := binFacts hok hbin hdh
  have hnn := ConLecheX86.Link.isSome_nodes_of_decodeL hdh
  obtain ⟨hhl, hh32⟩ := kid_lt hok hnn
  have ha32 : a < 2 ^ 32 := Nat.lt_trans halt hh32
  have hb32 : b < 2 ^ 32 := Nat.lt_trans hblt hh32
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hBw
  have hr15 : s.regs.r15.toBitVec.toNat < 2 ^ 64 := s.regs.r15.toBitVec.isLt
  have hlenw := hok.arena.len
  have htopw := hok.wf.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hdil : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by lia
  have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
    simp only [BitVec.toNat_setWidth]; lia
  have hspN : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat := by rw [hsp]
  obtain ⟨hsa32, hstk32, e32⟩ :=
    stack_down2 (m := 24) (n := 8) hsa (by lia) (by lia) (by lia)
  obtain ⟨hrdF, hwrF⟩ := StackArea.guard (slack := 32) hsa (by lia)
  simp only [goBelowM, goMC, MCells, StoreCells2, HotCells, LimitCell, StackCells, MachineData.noMem]
  rw [← h14, ← h15, ← hsp]
  rw [split32 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)]
  xrun hk
  xcallHe hrec with (⟨x.st, x.img, x.vi, x.ks, x.us, x.p, x.z, x.mb, x.ws, x.lim, x.lo, a⟩ : MArgs V) (frame := F3)
  case hd => decide
  case hmem =>
    simp only [goBelowM, goMC, MCells, StoreCells2, HotCells, LimitCell, StackCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]
    first | xent | xentU
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [goBelowM, goMC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hst.kid hda, hbx, hbp, h12m, lo_half0 hdi hfo ha32 hb32⟩, by lia⟩
  case hacc =>
    simp only [goBelowM, goMC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hMw, hsa32⟩
  case hstk => exact hstk32
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      any_of (by xent) hm'⟩))
  case hret =>
    intro s1 hres1
    simp only [goBelowM, goMC]
    refine wpS_open4 (fun st1 img1 vi1 ws1 hφ => ?_)
    obtain ⟨hmo1, hok1, hV1, hVA1, hstep1, hext1, hdec1, hme1⟩ := hφ
    simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmo1 hVA1 hdec1
    have hlen1 : img1.us.length = x.img.us.length := hstep1.1.len
    have htop1 : x.img.top ≤ img1.top := hstep1.1.top
    have hfo1 : u64At img1.us (x.h + 2) = pack a b := by
      rw [old_u64 hstep1.1 (show x.h + 2 + 2 ≤ x.img.top by lia)]; exact hfo
    have hrb1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hrb
    have hdil1 : x.h + 3 < img1.us.length := by lia
    have hr1 : s1.regs.rax.toBitVec.toNat < 2 ^ 32 :=
      (kid_lt hok1 (ConLecheX86.Link.isSome_nodes_of_decodeL hdec1)).2
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom ⟨hS4, hBw, hTA, hTL, hTP⟩ hstep1.1.len hstep1.1.tabs hstep1.1.keep
    have hdb1 : (st1.decodeL b).isSome = true := decodeL_some_ext hext1 hdb
    simp only [MCells, StoreCells2, HotCells, LimitCell, StackCells]
    xrun hk
    xcallHe hrec with
      (⟨st1, img1, vi1, x.ks, x.us, x.p, x.z, x.mb, ws1, x.lim, x.lo, b⟩ : MArgs V) (frame := F4)
    case hd => decide
    case hmem =>
      simp only [goBelowM, goMC, MCells, StoreCells2, HotCells, LimitCell, StackCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero]
      first | xent | xentU
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [goBelowM, goMC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨hst.next hok1 hV1 hext1 hme1 hdb1, hbx, hbp, h12m, hi_half0 hax hfo1 ha32 hb32⟩, by lia⟩
    case hacc =>
      simp only [goBelowM, goMC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hsa1, hVA1, hMw, hsa32⟩
    case hstk => exact hstk32
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s2 hres2
      simp only [goBelowM, goMC]
      refine wpS_open4 (fun st2 img2 vi2 ws2 hφ => ?_)
      obtain ⟨hmo2, hok2, hV2, hVA2, hstep2, hext2, hdec2, hme2⟩ := hφ
      simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmo2 hVA2 hdec2
      have hlen2 : img2.us.length = img1.us.length := hstep2.1.len
      have hfo2 : u64At img2.us (x.h + 2) = pack a b := by
        rw [old_u64 hstep2.1 (show x.h + 2 + 2 ≤ img1.top by lia)]; exact hfo1
      have hrb2 : RdOK s.regs.r15.toBitVec (4 * img2.us.length) := by rw [hlen2]; exact hrb1
      have hdil2 : x.h + 3 < img2.us.length := by lia
      have hr2 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 :=
        (kid_lt hok2 (ConLecheX86.Link.isSome_nodes_of_decodeL hdec2)).2
      have hstep12 : StoreStep2 x.st st2 x.img img2 := step_trans hstep1 hstep2 hok1 hext2 hext1
      have hext12 : x.st.Ext st2 := ConLecheX86.Model.Store.Ext.trans hext1 hext2
      have hd1' : (st2.decodeL s1.regs.rax.toBitVec.toNat).isSome = true := decodeL_some_ext hext2 hdec1
      have hw1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat =
          s1.regs.rax.toBitVec.toNat := by simp only [BitVec.toNat_setWidth]; lia
      have hw2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat =
          s2.regs.rax.toBitVec.toNat := by simp only [BitVec.toNat_setWidth]; lia
      have hclo : img2.us.getD
          ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2) 0#32 =
          BitVec.ofNat 32 a := lo32 hax hfo2 ha32 hb32
      have hchi : img2.us.getD
          ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 3) 0#32 =
          BitVec.ofNat 32 b := hi32 hax hfo2 ha32 hb32
      have hrunB := bin_run hbin hlp halt hblt hmo1 hmo2
      have hVA2T : V.acc t.regs.r14.toBitVec vi2 := by rw [← h14]; exact hVA2
      simp only [MCells, StoreCells2, HotCells, LimitCell, StackCells]
      xrun hk
      ·
        xcut (.mk st2 img2 vi2 ws2 s1.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat)
        · exact ⟨⟨by first | (rw [← hsp]) | (show _ = _; rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hbxs, hbps, h12s, h14, h15, rfl,
            hkept, halT, hst, hmbt, haccT, hstkT, hgT, hax, hok2, hV2, hVA2T, hstep12, hext12, hme2⟩,
            hw1, hw2, hd1', hdec2, _, a, b, hbin, hrunB⟩
        · simp only [FrameMem, StoreCells2, HotCells, LimitCell]
          simp only [sub24_24, sub24_16, sub24_8, sub24_4, sub24_m8]
          rw [hmb, ← h13s]
          xsep hm
      ·
        xcut (.mk st2 img2 vi2 ws2 s1.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat)
        · exact ⟨⟨by first | (rw [← hsp]) | (show _ = _; rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hbxs, hbps, h12s, h14, h15, rfl,
            hkept, halT, hst, hmbt, haccT, hstkT, hgT, hax, hok2, hV2, hVA2T, hstep12, hext12, hme2⟩,
            hw1, hw2, hd1', hdec2, _, a, b, hbin, hrunB⟩
        · simp only [FrameMem, StoreCells2, HotCells, LimitCell]
          simp only [sub24_24, sub24_16, sub24_8, sub24_4, sub24_m8]
          rw [hmb, ← h13s]
          xsep hm
      ·
        have hra : s1.regs.rax.toBitVec.toNat = a := by
          have key : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 a := by
            rw [← hclo]; assumption
          exact (eq32 rfl hr1 ha32).mp key
        have hrb' : s2.regs.rax.toBitVec.toNat = b := by
          have key : BitVec.setWidth 32 s2.regs.rax.toBitVec = BitVec.ofNat 32 b := by
            rw [← hchi]; assumption
          exact (eq32 rfl hr2 hb32).mp key
        have hself : substLWF2 x.st x.ks x.us x.h = some (x.h, st2) := by
          rw [hrunB, hra, hrb']; exact bin_hit hbin hok2.wf hext12
        have hw3 : (BitVec.setWidth 64 (BitVec.setWidth 32
            (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)))).toNat = x.h := by
          simp only [BitVec.toNat_setWidth]; lia
        xcut (.put st2 img2 vi2 ws2)
        · refine ⟨⟨by first | (rw [← hsp]) | (show _ = _; rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hbxs, hbps, h12s, h14, h15, rfl,
            hkept, halT, hst, hmbt, haccT, hstkT, hgT, hax, hok2, hV2, hVA2T, hstep12, hext12, hme2⟩, ?_, ?_⟩
          · try dsimp only
            first | (rw [hw3]; exact hself) | (rw [hax]; exact hself)
          · try dsimp only
            first | (rw [hw3]; exact decodeL_some_ext hext12 hdh) | (rw [hax]; exact decodeL_some_ext hext12 hdh)
        · simp only [FrameMem, StoreCells2, HotCells, LimitCell]
          simp only [sub24_24, sub24_16, sub24_8, sub24_4, sub24_m8]
          rw [hmb, ← h13s]
          xsep hm

/-! ## The maker of a changed node -/

set_option maxHeartbeats 4000000 in
theorem r_mkM {k : Nat} (hk : XInfixAt codeG k) (V : Tables2) (nb : Nat)
    (hmkm : (mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hmki : (mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (x : MArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st : Store) (img : StoreImg2) (vi : V.Img)
    (ws : List (BitVec 64)) (u v : Nat) :
    (cutsM V nb x R ra t).Region ((goBelowM V nb).Outcome 0 x R ra t) (.mk st img vi ws u v) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hal, hst, hmbt, hacc, hstk, hg, h13, hok, hV, hVA, hstep, hext,
    hme⟩, hdi, hsi, hdu, hdv, m, a, b, hbin, hrun⟩ := hpre
  obtain ⟨hsaT, -, hMw, hsa⟩ := id hacc
  have hdh := hst.hdec
  have hlim := hst.room
  obtain ⟨-, -, -, -, htop3, htag0, -⟩ := binFacts hst.ok hbin hdh
  have htag : fld (hdrAt img.us x.h) 0 8 = (if m then 18 else 19) := by
    rw [old_hdr hstep.1 (show x.h < x.img.top by lia)]; exact htag0
  have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img := by
    rw [h14, h15]; exact StoreAcc2.of_geom hsaT hstep.1.len hstep.1.tabs hstep.1.keep
  obtain ⟨hS4, hBw, hTA, hTL, hTP⟩ := id hsa2
  have hrb : RdOK s.regs.r15.toBitVec (4 * img.us.length) := hBw
  have hlen : img.us.length = x.img.us.length := hstep.1.len
  have hhl := (kid_lt hst.ok (ConLecheX86.Link.isSome_nodes_of_decodeL hdh)).1
  have hdil : s.regs.r13.toBitVec.toNat < img.us.length := by lia
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    have := t.regs.rsp.toBitVec.isLt
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hsa32, hstk32, e32⟩ :=
    stack_down2 (m := 24) (n := 8) hsa (by lia) (by lia) (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec from hsp.symm] at hsa32 hstk32 e32
  have hVAs : V.acc s.regs.r14.toBitVec vi := by rw [h14]; exact hVA
  have hT8 := tag8 (us := img.us) (r := s.regs.r13.toBitVec) h13 htag
  have hmkm' : (mkVC2 V (fun st _ t => (st.decodeL t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeL t.regs.rsi.toBitVec.toNat).isSome)
      (fun st t => st.mkLMax2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]).Meets 0
      (Kraken.Labels.label! "st_mk_lmax") := hmkm
  have hmki' : (mkVC2 V (fun st _ t => (st.decodeL t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeL t.regs.rsi.toBitVec.toNat).isSome)
      (fun st t => st.mkLIMax2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]).Meets 0
      (Kraken.Labels.label! "st_mk_limax") := hmki
  simp only [FrameMem, StoreCells2, HotCells, LimitCell]
  cases m
  ·
    have hT : BitVec.setWidth 8 (img.us.getD s.regs.r13.toBitVec.toNat 0#32) = BitVec.ofNat 8 19 := hT8
    have n18 := tagNe8 hT 18
    xrun hk
    xcallHe hmki' with (⟨st, img, vi⟩ : MkArgs2 V) (frame := F5)
    case hd => decide
    case hmem =>
      simp only [mkVC2, StoreCells2, HotCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_emp]
      rw [memRegion_zero]
      first | xent | xentU
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hargs =>
      simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hok, hV, by rw [hdi]; exact hdu, by rw [hsi]; exact hdv⟩
    case hacc =>
      simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hsa2, hVAs, trivial⟩
    case hstk => exact hstk32
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨he1, -, e14, e15, edf, ek⟩ := hends
      exact Runs.done (Or.inl (Or.inr ⟨⟨he1 ▸ ConLecheX86.Prove.Exit.GiveUp.exhausted, e14.trans h14, e15.trans h15, edf,
        ConLecheX86.Prove.Exit.kept_trans hkept ek⟩, any_of (by xent) hm'⟩))
    case hret =>
      intro s1 hres1
      simp only [mkVC2]
      refine Subst.wpS_open3 (fun st3 img3 vi3 hφ => ?_)
      obtain ⟨hmk3, hok3, hV3, hVA3, hgr3, hf3, -⟩ := hφ
      simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmk3 hVA3 hf3
      rw [hdi, hsi] at hmk3
      obtain ⟨U1, hU1⟩ := Option.isSome_iff_exists.mp hdu
      obtain ⟨U2, hU2⟩ := Option.isSome_iff_exists.mp hdv
      obtain ⟨-, hx3, hd3⟩ := ConLecheX86.Link.mkLIMax2_spec hok.wf hU1 hU2 hmk3
      have hi3 : st.intern2 (.l (.imax u v)) = some (s1.regs.rax.toBitVec.toNat, st3) := hmk3
      have hk3 : st.KidsOK (.l (.imax u v)) := by
        simp only [KidsOK, hU1, hU2, Option.isSome_some, and_self]
      have hstep3 : StoreStep2 x.st st3 x.img img3 :=
        step_trans hstep (step_intern hok hi3 hgr3 (hf3 2 (List.mem_singleton_self _)) hk3) hok hx3 hext
      have hrun3 : substLWF2 x.st x.ks x.us x.h = some (s1.regs.rax.toBitVec.toNat, st3) := by
        rw [hrun]; exact hmk3
      simp only [StoreCells2, HotCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_emp]
      xrun hk
      xcut (.put st3 img3 vi3 ws)
      · exact ⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, hkept, hal, hst, hmbt, hacc, hstk, hg, h13, hok3, hV3,
          by rw [← h14]; exact hVA3, hstep3, ConLecheX86.Model.Store.Ext.trans hext hx3,
          memoM_ext hok.wf2 (ConLecheX86.Prove.F5c.lvOK_ext hext hst.lv) hx3 hok3.wf2 hme⟩, hrun3, by rw [hd3]; rfl⟩
      · simp only [FrameMem, StoreCells2, HotCells, LimitCell]
        try simp only [memRegion_zero, emp_sepConj] at hm
        xsep hm
  ·
    have hT : BitVec.setWidth 8 (img.us.getD s.regs.r13.toBitVec.toNat 0#32) = BitVec.ofNat 8 18 := hT8
    have n18 := hT
    xrun hk
    xcallHe hmkm' with (⟨st, img, vi⟩ : MkArgs2 V) (frame := F5)
    case hd => decide
    case hmem =>
      simp only [mkVC2, StoreCells2, HotCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_emp]
      rw [memRegion_zero]
      first | xent | xentU
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hargs =>
      simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hok, hV, by rw [hdi]; exact hdu, by rw [hsi]; exact hdv⟩
    case hacc =>
      simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hsa2, hVAs, trivial⟩
    case hstk => exact hstk32
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨he1, -, e14, e15, edf, ek⟩ := hends
      exact Runs.done (Or.inl (Or.inr ⟨⟨he1 ▸ ConLecheX86.Prove.Exit.GiveUp.exhausted, e14.trans h14, e15.trans h15, edf,
        ConLecheX86.Prove.Exit.kept_trans hkept ek⟩, any_of (by xent) hm'⟩))
    case hret =>
      intro s1 hres1
      simp only [mkVC2]
      refine Subst.wpS_open3 (fun st3 img3 vi3 hφ => ?_)
      obtain ⟨hmk3, hok3, hV3, hVA3, hgr3, hf3, -⟩ := hφ
      simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmk3 hVA3 hf3
      rw [hdi, hsi] at hmk3
      obtain ⟨U1, hU1⟩ := Option.isSome_iff_exists.mp hdu
      obtain ⟨U2, hU2⟩ := Option.isSome_iff_exists.mp hdv
      obtain ⟨-, hx3, hd3⟩ := ConLecheX86.Link.mkLMax2_spec hok.wf hU1 hU2 hmk3
      have hi3 : st.intern2 (.l (.max u v)) = some (s1.regs.rax.toBitVec.toNat, st3) := hmk3
      have hk3 : st.KidsOK (.l (.max u v)) := by
        simp only [KidsOK, hU1, hU2, Option.isSome_some, and_self]
      have hstep3 : StoreStep2 x.st st3 x.img img3 :=
        step_trans hstep (step_intern hok hi3 hgr3 (hf3 2 (List.mem_singleton_self _)) hk3) hok hx3 hext
      have hrun3 : substLWF2 x.st x.ks x.us x.h = some (s1.regs.rax.toBitVec.toNat, st3) := by
        rw [hrun]; exact hmk3
      simp only [StoreCells2, HotCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_emp]
      xrun hk
      xcut (.put st3 img3 vi3 ws)
      · exact ⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, hkept, hal, hst, hmbt, hacc, hstk, hg, h13, hok3, hV3,
          by rw [← h14]; exact hVA3, hstep3, ConLecheX86.Model.Store.Ext.trans hext hx3,
          memoM_ext hok.wf2 (ConLecheX86.Prove.F5c.lvOK_ext hext hst.lv) hx3 hok3.wf2 hme⟩, hrun3, by rw [hd3]; rfl⟩
      · simp only [FrameMem, StoreCells2, HotCells, LimitCell]
        try simp only [memRegion_zero, emp_sepConj] at hm
        xsep hm

/-! ## The write of the memo's word, the return -/

set_option maxHeartbeats 4000000 in
theorem r_putM {k : Nat} (hk : XInfixAt codeG k) (V : Tables2) (nb : Nat)
    (x : MArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st : Store) (img : StoreImg2) (vi : V.Img)
    (ws : List (BitVec 64)) :
    (cutsM V nb x R ra t).Region ((goBelowM V nb).Outcome 0 x R ra t) (.put st img vi ws) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hal, hst, hmbt, hacc, hstk, hg, h13, hok, hV, hVA, hstep, hext,
    hme⟩, hrun, hdr⟩ := hpre
  obtain ⟨hsaT, -, hMw, hsa⟩ := id hacc
  have hdh := hst.hdec
  have hlim := hst.room
  have hh32 := (kid_lt hst.ok (ConLecheX86.Link.isSome_nodes_of_decodeL hdh)).2
  have hr32 := (kid_lt hok (ConLecheX86.Link.isSome_nodes_of_decodeL hdr)).2
  have hmb : s.regs.r12.toBitVec = x.mb := by rw [h12]; exact hmbt
  have hwl : ws.length = 256 := hme.1
  have hpl := place_lt s.regs.r13.toBitVec
  have hpl' := place_lt' s.regs.r13.toBitVec
  have hMs : WrOK s.regs.r12.toBitVec (8 * ws.length) := by rw [hmb, hwl]; exact hMw
  have hspT : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    have := t.regs.rsp.toBitVec.isLt
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hrdF, hwrF⟩ := StackArea.guard (slack := 32) hsa (by lia)
  have hrr24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := by
    have := hstk.1; rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    rw [← hspT]; exact this
  have hrr16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 :=
    RdOK.within hrdF (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hword := slot_word (r := s.regs.rax.toBitVec) (h := s.regs.r13.toBitVec) (by rw [h13]; exact hh32) hr32
  have hput := memoM_put (i := ((11400714819323198485#64 * s.regs.r13.toBitVec) >>> 56).toNat) hst.ok.wf2 hst.lv hext
    hok.wf2 hme hdh hrun hdr hh32 (by rw [hword, h13])
  simp only [FrameMem, StoreCells2, HotCells, LimitCell]
  xrun hk
  xend
  refine ret_goM (by first | (show s.regs.rsp.toBitVec + 32#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) | (rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) hdf
    ⟨hbx, hbp, h12, rfl, h14, h15⟩ hkept ⟨hrun, hok, hV, hVA, hstep, hext, hdr, hput⟩ ?_
  simp only [MCells, StoreCells2, HotCells, LimitCell, StackCells]
  rw [split32s (lo := x.lo) (r := t.regs.rsp.toBitVec) (by lia), ← hmb, ← h14, ← h15]
  rw [hspT]
  have a1 : s.regs.rsp.toBitVec + 24#64 - 8#64 = s.regs.rsp.toBitVec + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : s.regs.rsp.toBitVec + 24#64 - 16#64 = s.regs.rsp.toBitVec + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : s.regs.rsp.toBitVec + 24#64 - 24#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : s.regs.rsp.toBitVec + 24#64 - 20#64 = s.regs.rsp.toBitVec + 4#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a5 : s.regs.rsp.toBitVec + 24#64 - 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [a1, a2, a3, a4, a5]
  xsep hm

/-! ## The walk, by induction on the handle -/

/-- Every call of the walk whose handle is below `n` meets the contract. -/
theorem meets_belowM {k : Nat} (hk : XInfixAt codeG k) (V : Tables2)
    (hmks : (mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmkm : (mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hmki : (mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    ∀ n, (goBelowM V n).Meets 0 (Kraken.Labels.label! "lvl_subst_m_go")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := meets_belowM hk V hmks hmkm hmki n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cutsM V (n + 1) x R ra t).runs_label
      (fun | .entry => r_entryM hk V (n + 1) x R ra t
           | .param => r_paramM hk V (n + 1) x R ra t
           | .succ => r_succM hk V n hrec hmks x R ra t
           | .walk => r_walkM hk V n hrec x R ra t
           | .mk st img vi ws u v => r_mkM hk V (n + 1) hmkm hmki x R ra t st img vi ws u v
           | .put st img vi ws => r_putM hk V (n + 1) x R ra t st img vi ws)
      .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
        hstk⟩ hmem

/-- **`lvl_subst_m_go` meets `goMC`**: every handle is below some bound. -/
theorem goMC_meets_code {k : Nat} (hk : XInfixAt codeG k) (V : Tables2)
    (hmks : (mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmkm : (mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hmki : (mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (goMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m_go") := by
  intro x R ra t hcall hargs hacc hstk
  exact meets_belowM hk V hmks hmkm hmki (x.h + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

end ConLecheX86.F2.Prove.Lvl.SubstM
