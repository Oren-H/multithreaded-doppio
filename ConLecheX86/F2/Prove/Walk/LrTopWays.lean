import ConLecheX86.F2.Prove.Walk.LrTopC
import ConLecheX86.F2.Prove.Walk.LrTopCode
import ConLecheX86.F2.Prove.Walk.WmLv
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.Hand.Lx.Sim

open Kraken.X64

open Kraken.X64.Parser
open Kraken.X64.SysV (SavedRegs)
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F7 (LimitCell cStackSlack)
open ConLecheX86.Prove.F5c (LvOK StackCells StackFit)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK)
open ConLecheX86.Hand.Lx (NaOK LxOK LxCells LxAcc lxWordsN)
open ConLecheX86.F2.Prove.Walk.WmLv (exitS_tail wmLvC)

namespace ConLecheX86.F2.Prove.Walk.LrTopWays
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Lr (TopArgs TopPre TopMem topC topF revTop twoTop idle topRd topFl)

/-! ## The model -/

/-- The values put into a term grow the store. -/
theorem revTop_grows {As : Array Expr} {args : Array Handle} {h r : Handle} {st st' : Store} {E : Expr} (hwf : st.WF)
    (ha : ArgsDec st args As) (hd : st.decodeE h = some E) (hrun : revTop args h st = some (r, st')) : Ext st st' := by
  unfold revTop instRevRangeWF2 at hrun
  simp only [Nat.min_self, Nat.sub_zero] at hrun
  split at hrun
  · cases hrun; exact Ext.refl _
  · split at hrun
    · cases hrun; exact Ext.refl _
    · split at hrun
      · split at hrun
        · rename_i r1 s1 hgo
          simp only [Option.some.injEq, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          exact (instRevGo_specF2 (Nat.le_refl _) _ (Nat.le_refl _) h 0 { st := st } E _ s1 ⟨hwf, ha, MemoOK.empty _ _⟩ hd hgo).2.1.ext
        · cases hrun
      · cases hrun

variable {V : Tables2}

/-! ## The memory -/

/-- The words of the substitution walk beside those of the level walk. -/
def restMem (x : TopArgs V) (S top tp kk c48 : BitVec 64) : SepProp :=
  ((S + 448#64) ↦₆₄ tp) ∗ (((S + 456#64) ↦₆₄ kk) ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ ((S + 3840#64) ↦₆₄ c48)))

/-- What `wm_lv` is given: the lowest byte of the stack is `lo`. -/
def lvArgs (x : TopArgs V) (lo : BitVec 64) : WmLv.Args V :=
  ⟨x.st, x.img, x.vi, x.L, x.cn, x.usn, x.e, x.o, x.c, x.us, x.ws, x.wbase, x.gen, x.lim, lo, x.lxb, x.lxws, x.nmOf⟩

theorem mem_lv (x : TopArgs V) (lo B S r top tp kk c48 : BitVec 64) (img : StoreImg2) (vi : V.Img) (gen : BitVec 32)
    (ws lxws : List (BitVec 64)) :
    StackCells lo r ∗ TopMem x B S top img vi tp kk gen ws c48 lxws =
      WmLv.Mem (lvArgs x lo) B S r img vi gen ws lxws ∗ restMem x S top tp kk c48 := by
  unfold TopMem Range.Cells WmLv.Mem restMem LimitCell ConLecheX86.Prove.F5c.WalkCells lvArgs
  simp only
  ac_rfl

variable [XHost]

/-! ## What the entry gives -/

/-- What the regions are given of the entry. -/
structure TopG (V : Tables2) (dm dd : Nat) (x : TopArgs V) (t : MachineData) : Prop where
  args : (topC V topFl dm dd).args x t.noMem
  acc : (topC V topFl dm dd).acc x t.noMem
  stk : StackOK dd t
  dd64 : dd < 2 ^ 64
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  slack : cStackSlack ≤ 48 + dm

/-- **Closed values, at depth 0**: what `inst_rev_range_c` asks. -/
theorem shutTop {V : Tables2} (x : Range.Args V) (e : Nat) (h : ∀ (j : Nat) (w : Handle), x.args[j]? = some w → lbrCut x.st w 0 = true) (d : BitVec 64)
    (hd : d = 0#64 := by rfl) : Wn.ShutAt x e d.toNat := ⟨fun _ _ w hw => h _ w hw, fun _ _ => Or.inl (by rw [hd]; rfl)⟩

/-- Closed values in a larger store. -/
theorem closed_ext {As : Array Expr} {args : Array Handle} {st st' : Store} (ha : ArgsDec st args As) (hx : Ext st st')
    (h : ∀ (j : Nat) (w : Handle), args[j]? = some w → lbrCut st w 0 = true) (j : Nat) (w : Handle) (hw : args[j]? = some w) : lbrCut st' w 0 = true := by
  have hj : j < args.size := by
    rcases Nat.lt_or_ge j args.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hw; cases hw
  have e := hw
  rw [Array.getElem?_eq_getElem hj] at e
  have e' := Option.some.inj e
  rw [lbrCut_ext hx (e' ▸ ha.2 _ hj (ha.1 ▸ hj))]
  exact h j w hw

/-- The routines called. -/
structure TopCal (V : Tables2) (dm : Nat) : Prop where
  range : ∀ dd, (Wn.rangeShC V topRd dd).Meets dd (Kraken.Labels.label! "inst_rev_range_c")
  lv : (wmLvC V).Meets 0 (Kraken.Labels.label! "wm_lv")

section
variable {dm dd : Nat} {x : TopArgs V} {t : MachineData}

/-- The room of a call of `inst_rev_range_c`. -/
theorem TopG.room (G : TopG V dm dd x t) : 4784 ≤ dm ∧ topRd = 16 := by
  have hs := G.slack
  unfold cStackSlack at hs
  exact ⟨by lia, rfl⟩

/-- The numbers of the stack. -/
theorem TopG.nums (G : TopG V dm dd x t) : 232 ≤ dd ∧ dd ≤ t.regs.rsp.toBitVec.toNat ∧ t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat ∧
    (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd).toNat = t.regs.rsp.toBitVec.toNat - dd := by
  obtain ⟨-, -, -, -, -, -, -, h1, h2, h3⟩ := G.args
  have h1' : 232 ≤ dd := h1
  have h2' : dd ≤ t.regs.rsp.toBitVec.toNat := h2
  have hd := G.dd64
  exact ⟨h1', h2', h3, by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia⟩

/-- The reservation is a stack area. -/
theorem TopG.area (G : TopG V dm dd x t) : StackArea (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) t.regs.rsp.toBitVec := by
  obtain ⟨h1, h2, h3, h4⟩ := G.nums
  have hal := G.al
  have hr := t.regs.rsp.toBitVec.isLt
  refine ⟨by lia, by lia, ?_⟩
  rw [h4, show t.regs.rsp.toBitVec.toNat + 8 - (t.regs.rsp.toBitVec.toNat - dd) = dd + 8 by lia]
  exact G.stk.2

theorem TopG.cells (G : TopG V dm dd x t) : memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd =
    StackCells (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) t.regs.rsp.toBitVec := by
  obtain ⟨h1, h2, h3, h4⟩ := G.nums
  unfold StackCells
  rw [h4, show t.regs.rsp.toBitVec.toNat - (t.regs.rsp.toBitVec.toNat - dd) = dd by lia]

/-- What `wm_lv` asks of the ghost values. -/
theorem lv_pre (G : TopG V dm dd x t) (lo : BitVec 64) : WmLv.Pre (lvArgs x lo) := by
  have h := G.args.1
  exact ⟨h.ok, h.vok, h.view, h.link, h.rec_, h.et, h.eb.2, h.lvls, Nat.le_of_eq h.len.symm, h.wlen, h.wbase, h.stamps, h.lx, h.lxb, h.na, h.en, h.name⟩

end

/-! ## A tail call -/

/-- **A tail call's outcome is the caller's**, the callee's reservation `d` being perhaps another: its own memory may hold the rest. -/
theorem tail_out {α β : Type} {c : Contract β} {C : Contract α} {d dd : Nat} {y : β} {x : α} {F R : SepProp} {ra : Int64}
    {t s : MachineData} {m : DataMem} {st : MachineState} (ho : c.Outcome d y (F ∗ R) ra { s with dmem := m } st)
    (hd : d ≤ 2 ^ 64) (hdd : dd ≤ 2 ^ 64) (hsp : s.regs.rsp = t.regs.rsp) (hsaved : SavedRegs t s)
    (hpost : ∀ u, memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.post y s.noMem u ∗ F) ⊢
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ C.post x t.noMem u)
    (hres : ∀ u, C.res x t.noMem u) (hends : ∀ a u, c.ends y s.noMem a u → C.ends x t.noMem a u) : C.Outcome dd x R ra t st := by
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hm⟩, -, -⟩ | ⟨he, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, h2, ?_, ?_⟩, Kept.intro, hres _⟩
    · rw [h1]; show s.regs.rsp.toBitVec + 8 = _; rw [hsp]
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsaved
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h3
      exact ⟨g1.trans a1, g2.trans a2, g3.trans a3, g4.trans a4, g5.trans a5, g6.trans a6⟩
    · have hj := sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_join_owned hd h) hm)
      have hj' : st.data.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
          (c.post y s.noMem st.data.noMem ∗ (F ∗ R))) := by rw [← hsp]; exact hj
      refine sysv_ret_mem hdd (Satisfies.mono (sepConj_mono_right ?_) hj')
      rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, sepConj_assoc (memRegion _ d)]
      exact sepConj_mono_left (hpost _)
  · refine Or.inr ⟨hends _ _ he, Satisfies.mono ?_ hm⟩
    rw [← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _)

omit [XHost] in
theorem ex_elim {α : Type} {P : α → SepProp} {F Q : SepProp} (h : ∀ a, P a ∗ F ⊢ Q) : (∃∗ a, P a) ∗ F ⊢ Q := by
  rw [sepExists_sepConj]; exact sepExists_elim h

omit [XHost] in
theorem pu_elim {φ : Prop} {C F Q : SepProp} (h : φ → (C ∗ F ⊢ Q)) : (⌜φ⌝ ∗ C) ∗ F ⊢ Q := by
  rw [sepConj_assoc]; exact pure_elim h

/-- **What a call leaves is `topC`'s post.** -/
theorem top_post {dm dd : Nat} {x : TopArgs V} {t u : MachineData} {F : SepProp} (st' : Store) (img' : StoreImg2) (vi' : V.Img)
    (tp kk : BitVec 64) (gen' : BitVec 32) (ws' : List (BitVec 64)) (c' : BitVec 64) (lxws' : List (BitVec 64))
    (h : topF x.ph x.ks x.us x.args t.regs.rdi.toBitVec.toNat x.st = some (u.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧
      V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ Ext x.st st' ∧ ws'.length = aWords ∧ StampsLe gen' ws' ∧ LxOK st' x.lxb lxws' ∧ NaOK x.nmOf x.lxb lxws')
    (hm : F ⊢ TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec img' vi' tp kk gen' ws' c' lxws') :
    F ⊢ (topC V topFl dm dd).post x t.noMem u :=
  entails_trans hm (Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right tp
    (Entails.sepExists_right kk (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right c'
      (Entails.sepExists_right lxws' (SepProp.pure_intro h))))))))))

/-! ## The two jumps -/

/-- The registers a jump leaves: those of the entry. -/
def Same (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rsp = t.regs.rsp ∧ SavedRegs t s ∧ s.df = false

inductive Way | rev | lv

/-- The memory at a jump: that of the entry. -/
def jmpMem (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
    (TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 x.lxws ∗ R))

def jcuts (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Way where
  lab | .rev => "inst_lr__rev" | .lv => "inst_lr__lv"
  pre
    | .rev => fun s => Same t s ∧ topF x.ph x.ks x.us x.args t.regs.rdi.toBitVec.toNat x.st = revTop x.args t.regs.rdi.toBitVec.toNat x.st
    | .lv => fun s => Same t s ∧ s.regs.rcx = t.regs.rcx ∧
        topF x.ph x.ks x.us x.args t.regs.rdi.toBitVec.toNat x.st = instLPWTF2 memoAlways x.st x.ks x.us t.regs.rdi.toBitVec.toNat
  mem _ _ := Satisfies (jmpMem dd x R ra t)
  meas _ _ := 0

set_option maxHeartbeats 4000000 in
/-- **The jump to `inst_rev_range_c`.** -/
theorem r_rev {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) {dm dd : Nat} (cal : TopCal V dm) (x : TopArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (G : TopG V dm dd x t) : (jcuts dd x R ra t).Region ((topC V topFl dm dd).Outcome dd x R ra t) .rev := by
  xenter hk
  obtain ⟨⟨hdi, hsi, hdx, hsp, hsaved, hdf⟩, hF⟩ := hpre
  obtain ⟨-, -, -, -, h14, h15⟩ := id hsaved
  obtain ⟨hP, -, hrdx, htop, hrdi, hE, -⟩ := id G.args
  obtain ⟨n1, n2, n3, n4⟩ := G.nums
  obtain ⟨r2, r3⟩ := G.room
  obtain ⟨hsa, hva, hwa, hra, hlx, hea⟩ := id G.acc
  simp only [jmpMem]
  xrun hk
  have hrs : x.st.decodeE s.regs.rdi.toBitVec.toNat = some x.E := by rw [hdi]; exact hE
  refine exitS_tail (cal.range dd) (x := x.toArgs) (ra := ra)
    (R := (LxCells t.regs.r14.toBitVec x.lxb x.lxws ∗ EnvCells t.regs.r14.toBitVec x.e) ∗ R) (by have := G.dd64; lia) ?_ ?_ hdf ?_ ?_ ?_ ?_
  · show _ ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        Range.Cells s.regs.r14.toBitVec s.regs.rsi.toBitVec x.toArgs x.top0 x.k0 x.gen x.ws x.c0) ∗ _)
    rw [hsp, h14, h15, hsi]
    exact Entails.of_eq (by unfold TopMem; ac_rfl)
  · show s.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hsp]; exact G.al
  · refine ⟨⟨hP.ok, hP.vok, hP.args, ?_, ?_, ?_, hrs, hP.wlen, hP.wbase, hP.stamps, by lia, by lia, ?_, fun _ => ?_⟩, shutTop _ _ hP.closed _⟩
    · show s.regs.rdx.toBitVec.toNat = _
      rw [hdx]; exact hrdx
    · show _ ≤ s.regs.rsi.toBitVec.toNat
      rw [hsi]; exact htop
    · show s.regs.rdi.toBitVec.toNat < _
      rw [hdi]; exact hrdi
    · show 32 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp]; lia
    · show s.regs.rsp.toBitVec.toNat + 4816 + topRd ≤ _
      rw [hsp]; lia
  · refine ⟨?_, ?_, hwa, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec _
      rw [h14, h15]; exact hsa
    · show V.acc s.regs.r14.toBitVec _
      rw [h14]; exact hva
    · show RdOK (s.regs.rsi.toBitVec - _) _
      rw [hsi]; exact hra
  · show StackAt dd s.regs.rsp.toBitVec
    rw [hsp]; exact G.stk
  · intro m1 st _ ho
    refine Or.inl (tail_out (t := t) ho (by have := G.dd64; lia) (by have := G.dd64; lia) hsp hsaved (fun u => sepConj_mono_right ?_)
      (fun _ => trivial) ?_)
    · refine ex_elim fun st' => ex_elim fun img' => ex_elim fun vi' => ex_elim fun tp => ex_elim fun kk => ex_elim fun gen' => ex_elim fun ws' =>
        ex_elim fun c' => pu_elim fun ⟨q1, q2, q3, q4, q5, q6, q7⟩ => ?_
      have hrun : revTop x.args t.regs.rdi.toBitVec.toNat x.st = some (u.regs.rax.toBitVec.toNat, st') := by
        rw [← hdi]; unfold revTop; rw [Range.Args.size_args]; exact q1
      have hx := revTop_grows hP.ok.wf hP.args hE hrun
      refine top_post st' img' vi' tp kk gen' ws' c' x.lxws ⟨hF.trans hrun, q2, q3, by rw [← h14]; exact q4, q5, hx, q6, q7,
        hP.lx.grow ⟨hP.ok.wf2, q2.wf2, hx⟩, hP.na⟩ ?_
      show (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ V.cells s.regs.r14.toBitVec vi' ∗
        Range.Cells s.regs.r14.toBitVec s.regs.rsi.toBitVec x.toArgs tp kk gen' ws' c') ∗ _ ⊢ _
      rw [h14, h15, hsi]
      exact Entails.of_eq (by unfold TopMem; ac_rfl)
    · rintro a u ⟨rfl, h1, h2, h3, h4⟩
      exact ⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h1.trans h14, h2.trans h15, h3, Kept.intro⟩

set_option maxHeartbeats 4000000 in
/-- **The jump to `wm_lv`.** -/
theorem r_lv {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) {dm dd : Nat} (cal : TopCal V dm) (x : TopArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (G : TopG V dm dd x t) : (jcuts dd x R ra t).Region ((topC V topFl dm dd).Outcome dd x R ra t) .lv := by
  xenter hk
  obtain ⟨⟨hdi, hsi, hdx, hsp, hsaved, hdf⟩, hcx, hF⟩ := hpre
  obtain ⟨-, -, -, -, h14, h15⟩ := id hsaved
  obtain ⟨hP, hrcx, -, -, hrdi, hE, -⟩ := id G.args
  obtain ⟨n1, n2, n3, n4⟩ := G.nums
  obtain ⟨hsa, hva, hwa, hra, hlx, hea⟩ := id G.acc
  simp only [jmpMem]
  xrun hk
  refine exitS_tail cal.lv (x := lvArgs x (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd)) (ra := ra)
    (R := restMem x t.regs.r14.toBitVec t.regs.rsi.toBitVec x.top0 x.k0 x.c0 ∗ R) (by decide) ?_ ?_ hdf ?_ ?_ ?_ ?_
  · show _ ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      (WmLv.Mem _ s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rsp.toBitVec x.img x.vi x.gen x.ws x.lxws ∗ _)
    rw [hsp, h14, h15, G.cells, memRegion_zero, emp_sepConj, ← sepConj_assoc (WmLv.Mem _ _ _ _ _ _ _ _ _), ← mem_lv, sepConj_assoc]
    exact entails_refl _
  · show s.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hsp]; exact G.al
  · refine ⟨lv_pre G _, ?_, ?_, ⟨x.E, ?_⟩, ?_, ?_⟩
    · show s.regs.rcx.toBitVec.toNat = x.L
      rw [hcx]; exact hrcx
    · show s.regs.rdi.toBitVec.toNat < _
      rw [hdi]; exact hrdi
    · show x.st.decodeE s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hE
    · show (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd).toNat + cStackSlack ≤ x.lim.toNat
      have := G.slack
      lia
    · show (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd).toNat + 48 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp]; lia
  · refine ⟨?_, ?_, hea, hwa, ?_, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec _
      rw [h14, h15]; exact hsa
    · show V.acc s.regs.r14.toBitVec _
      rw [h14]; exact hva
    · show StackArea _ s.regs.rsp.toBitVec
      rw [hsp]; exact G.area
    · show LxAcc s.regs.r14.toBitVec _
      rw [h14]; exact hlx
  · show StackAt 0 s.regs.rsp.toBitVec
    rw [hsp]; exact G.stk.mono (by lia) G.dd64
  · intro m1 st _ ho
    refine Or.inl (tail_out (t := t) ho (by decide) (by have := G.dd64; lia) hsp hsaved (fun u => ?_) (fun _ => trivial) ?_)
    · rw [memRegion_zero, emp_sepConj, G.cells]
      refine ex_elim fun st' => ex_elim fun img' => ex_elim fun vi' => ex_elim fun gen' => ex_elim fun ws' => ex_elim fun lxws' =>
        pu_elim fun ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, _⟩ => ?_
      have hrun : instLPWTF2 memoAlways x.st x.ks x.us t.regs.rdi.toBitVec.toNat = some (u.regs.rax.toBitVec.toNat, st') := by
        rw [← hdi]; exact q1
      have hx := (ConLecheX86.F2.Prove.F5c.instLPWTF2_grows hP.ok.wf2 hP.lv (by rw [show x.st.decodeE _ = _ from hE]; rfl) hrun).2.1
      show WmLv.Mem _ s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rsp.toBitVec img' vi' gen' ws' lxws' ∗ _ ⊢ _
      rw [h14, h15, hsp, ← mem_lv]
      exact sepConj_mono_right (top_post st' img' vi' x.top0 x.k0 gen' ws' x.c0 lxws' ⟨hF.trans hrun, q2, q3, by rw [← h14]; exact q4, q5.1, hx, q6, q7, q8, q9⟩
        (entails_refl _))
    · rintro a u ⟨h0, h1, h2, h3, h4⟩
      exact ⟨h0, h1.trans h14, h2.trans h15, h3, Kept.intro⟩

/-- **Every run from `inst_lr__rev` ends in an outcome of `topC`**, when the substitution walk is what `inst_lr` gives here. -/
theorem rev_runs {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) {dm dd : Nat} (cal : TopCal V dm) (x : TopArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (G : TopG V dm dd x t) {s : MachineData} (hs : Same t s)
    (hF : topF x.ph x.ks x.us x.args t.regs.rdi.toBitVec.toNat x.st = revTop x.args t.regs.rdi.toBitVec.toNat x.st)
    (hm : s.dmem ⊨ jmpMem dd x R ra t) : Runs (Kraken.Labels.label! "inst_lr__rev") s ((topC V topFl dm dd).Outcome dd x R ra t) :=
  (jcuts dd x R ra t).runs_label (fun i => match i with | .rev => r_rev hk cal x R ra t G | .lv => r_lv hk cal x R ra t G) .rev rfl ⟨hs, hF⟩ hm

/-- **Every run from `inst_lr__lv` ends in an outcome of `topC`**, when the level walk is what `inst_lr` gives here. -/
theorem lv_runs {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) {dm dd : Nat} (cal : TopCal V dm) (x : TopArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (G : TopG V dm dd x t) {s : MachineData} (hs : Same t s) (hcx : s.regs.rcx = t.regs.rcx)
    (hF : topF x.ph x.ks x.us x.args t.regs.rdi.toBitVec.toNat x.st = instLPWTF2 memoAlways x.st x.ks x.us t.regs.rdi.toBitVec.toNat)
    (hm : s.dmem ⊨ jmpMem dd x R ra t) : Runs (Kraken.Labels.label! "inst_lr__lv") s ((topC V topFl dm dd).Outcome dd x R ra t) :=
  (jcuts dd x R ra t).runs_label (fun i => match i with | .rev => r_rev hk cal x R ra t G | .lv => r_lv hk cal x R ra t G) .lv rfl ⟨hs, hcx, hF⟩ hm

/-! ## The frame -/

omit [XHost] in
/-- `n` bytes cut off the top of what lies between `d` and `a` bytes below `r`. -/
theorem rgn (r : BitVec 64) {a n d : Nat} (h : a + n ≤ d) (hd : d < 2 ^ 64) : memRegion (r - BitVec.ofNat 64 d) (d - a) =
    memRegion (r - BitVec.ofNat 64 (a + n)) n ∗ memRegion (r - BitVec.ofNat 64 d) (d - (a + n)) := by
  have e1 : r - BitVec.ofNat 64 a - BitVec.ofNat 64 (d - a) = r - BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e2 : r - BitVec.ofNat 64 a - BitVec.ofNat 64 n = r - BitVec.ofNat 64 (a + n) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e3 : r - BitVec.ofNat 64 (a + n) - BitVec.ofNat 64 (d - a - n) = r - BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h0 := region_top_split (r := r - BitVec.ofNat 64 a) (d := d - a) (n := n) (by lia) (by lia)
  rw [e1, e2, e3, show d - a - n = d - (a + n) by lia] at h0
  exact h0

/-- The words above the frame: the return address and the four saved registers. -/
def savedMem (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    (((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec))))

/-- The memory at `inst_lr__out`. -/
def outMem (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (img : StoreImg2) (vi : V.Img) (tp kk : BitVec 64) (gen : BitVec 32)
    (ws : List (BitVec 64)) (c48 : BitVec 64) (lxws : List (BitVec 64)) : SepProp :=
  savedMem ra t ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 32) ∗
    (TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec img vi tp kk gen ws c48 lxws ∗ R))

/-- The four argument registers as the entry puts them into the frame. -/
def argsMem (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 112#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ (((t.regs.rsp.toBitVec - 120#64) ↦₆₄ t.regs.rdx.toBitVec) ∗
    (((t.regs.rsp.toBitVec - 128#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((t.regs.rsp.toBitVec - 136#64) ↦₆₄ t.regs.rdi.toBitVec)))

/-- The memory at `inst_lr__two`. -/
def twoMem (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  savedMem ra t ∗ (memRegion (t.regs.rsp.toBitVec - 104#64) 72 ∗ (argsMem t ∗ (memRegion (t.regs.rsp.toBitVec - 168#64) 32 ∗
    (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗
      (TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 x.lxws ∗ R)))))

omit [XHost] in
/-- The frame below the saved words, in one piece. -/
theorem frame_join (t : MachineData) {dd : Nat} (h : 232 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (t.regs.rsp.toBitVec - 104#64) 72 ∗ (argsMem t ∗ (memRegion (t.regs.rsp.toBitVec - 168#64) 32 ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168))) ⊢ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 32) := by
  rw [rgn _ (a := 32) (n := 72) (by lia) hd, rgn _ (a := 32 + 72) (n := 8) (by lia) hd, rgn _ (a := 32 + 72 + 8) (n := 8) (by lia) hd,
    rgn _ (a := 32 + 72 + 8 + 8) (n := 8) (by lia) hd, rgn _ (a := 32 + 72 + 8 + 8 + 8) (n := 8) (by lia) hd,
    rgn _ (a := 32 + 72 + 8 + 8 + 8 + 8) (n := 32) (by lia) hd]
  unfold argsMem
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
  exact sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _)))))

/-- The registers inside the frame. -/
def InF (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 168#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false

inductive FCut (V : Tables2)
  | two
  | out (st' : Store) (img' : StoreImg2) (vi' : V.Img) (tp kk : BitVec 64) (gen' : BitVec 32) (ws' : List (BitVec 64)) (c' : BitVec 64) (lxws' : List (BitVec 64))

/-- What `inst_lr` leaves in the store. -/
def Done (x : TopArgs V) (t : MachineData) (r : Nat) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32) (ws' lxws' : List (BitVec 64)) : Prop :=
  topF x.ph x.ks x.us x.args t.regs.rdi.toBitVec.toNat x.st = some (r, st') ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧
    V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ Ext x.st st' ∧ ws'.length = aWords ∧ StampsLe gen' ws' ∧ LxOK st' x.lxb lxws' ∧ NaOK x.nmOf x.lxb lxws'

def fcuts (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (FCut V) where
  lab | .two => "inst_lr__two" | .out .. => "inst_lr__out"
  pre
    | .two => fun s => InF t s ∧
        topF x.ph x.ks x.us x.args t.regs.rdi.toBitVec.toNat x.st = twoTop x.ks x.us x.args t.regs.rdi.toBitVec.toNat x.st
    | .out st' img' vi' _ _ gen' ws' _ lxws' => fun s => InF t s ∧ Done x t s.regs.rax.toBitVec.toNat st' img' vi' gen' ws' lxws'
  mem
    | .two => fun _ => Satisfies (twoMem dd x R ra t)
    | .out _ img' vi' tp kk gen' ws' c' lxws' => fun _ => Satisfies (outMem dd x R ra t img' vi' tp kk gen' ws' c' lxws')
  meas | .two => fun _ => 1 | .out .. => fun _ => 0

set_option maxHeartbeats 4000000 in
/-- **The way out.** -/
theorem r_out {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) {dm dd : Nat} (x : TopArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (G : TopG V dm dd x t) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (tp kk : BitVec 64) (gen' : BitVec 32)
    (ws' : List (BitVec 64)) (c' : BitVec 64) (lxws' : List (BitVec 64)) :
    (fcuts dd x R ra t).Region ((topC V topFl dm dd).Outcome dd x R ra t) (.out st' img' vi' tp kk gen' ws' c' lxws') := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf⟩, hD⟩ := hpre
  obtain ⟨n1, n2, n3, n4⟩ := G.nums
  have hdd := G.dd64
  have hrd : RdOK (s.regs.rsp.toBitVec + 136#64) 40 := by
    have := StackOK.rd G.stk hdd (j := 32) (n := 40) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec + 136#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 168#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 160#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 152#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 144#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 136#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [outMem, savedMem]
  generalize hW : (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 32) ∗
    (TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec img' vi' tp kk gen' ws' c' lxws' ∗ R)) = W
  rw [e32, e24, e16, e8, e0]
  xrun hk
  xend
  refine Or.inl ⟨rfl, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, Kept.intro, trivial⟩
  · show s.regs.rsp.toBitVec + 176#64 = t.regs.rsp.toBitVec + 8
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [← e32, ← e24, ← e16, ← e8, ← e0, ← hW] at hm
    refine sysv_ret_mem (by lia) (Satisfies.mono ?_ hm)
    rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd = memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 0) from rfl,
      rgn _ (a := 0) (n := 8) (by lia) hdd, rgn _ (a := 0 + 8) (n := 8) (by lia) hdd, rgn _ (a := 0 + 8 + 8) (n := 8) (by lia) hdd,
      rgn _ (a := 0 + 8 + 8 + 8) (n := 8) (by lia) hdd]
    simp only [sepConj_assoc]
    exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left
        (top_post st' img' vi' tp kk gen' ws' c' lxws' hD (entails_refl _))))))))

omit [XHost] in
theorem wpS_ex [XHost] {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A F : SepProp}
    {P : α → SepProp} (h : ∀ a, wpS p Q E s (Satisfies (A ∗ (P a ∗ F)))) : wpS p Q E s (Satisfies (A ∗ ((∃∗ a, P a) ∗ F))) := by
  intro m hm
  obtain ⟨g, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact h a m ⟨g, hh, hk⟩

omit [XHost] in
theorem wpS_pu [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ (C ∗ F)))) : wpS p Q E s (Satisfies (A ∗ ((⌜φ⌝ ∗ C) ∗ F))) := by
  intro m hm
  obtain ⟨g, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact h hh.1 m ⟨g, hh.2, hk⟩

omit [XHost] in
/-- The room below the frame: the return cell of a call and what `wm_lv` is given. -/
theorem room_lv (x : TopArgs V) (t : MachineData) {dd : Nat} (h : 232 ≤ dd) (hd : dd < 2 ^ 64) (hr : dd ≤ t.regs.rsp.toBitVec.toNat)
    (B S top tp kk c48 : BitVec 64) (img : StoreImg2) (vi : V.Img) (gen : BitVec 32) (ws lxws : List (BitVec 64)) :
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗ TopMem x B S top img vi tp kk gen ws c48 lxws =
      memRegion (t.regs.rsp.toBitVec - 176#64) 8 ∗ (WmLv.Mem (lvArgs x (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd)) B S (t.regs.rsp.toBitVec - 176#64)
        img vi gen ws lxws ∗ restMem x S top tp kk c48) := by
  rw [rgn _ (a := 168) (n := 8) (by lia) hd, ← mem_lv, sepConj_assoc]
  have e : memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - (168 + 8)) =
      StackCells (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (t.regs.rsp.toBitVec - 176#64) := by
    have e1 : (t.regs.rsp.toBitVec - 176#64).toNat - (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd).toNat = dd - (168 + 8) := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    unfold StackCells
    rw [e1]
  rw [e]

set_option maxHeartbeats 8000000 in
/-- **The levels, then the values.** -/
theorem r_two {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) {dm dd : Nat} (cal : TopCal V dm) (x : TopArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (G : TopG V dm dd x t) : (fcuts dd x R ra t).Region ((topC V topFl dm dd).Outcome dd x R ra t) .two := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf⟩, hF⟩ := hpre
  obtain ⟨hP, hrcx, hrdx, htop, hrdi, hE, -⟩ := id G.args
  obtain ⟨n1, n2, n3, n4⟩ := G.nums
  obtain ⟨r2, r3⟩ := G.room
  obtain ⟨hsa, hva, hwa, hra, hlx, hea⟩ := id G.acc
  have hdd := G.dd64
  have hal := G.al
  have hrd : RdOK s.regs.rsp.toBitVec 168 := by
    have := StackOK.rd G.stk hdd (j := 168) (n := 168) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 168 = s.regs.rsp.toBitVec from hsp.symm] at this
  have e112 : t.regs.rsp.toBitVec - 112#64 = s.regs.rsp.toBitVec + 56#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e120 : t.regs.rsp.toBitVec - 120#64 = s.regs.rsp.toBitVec + 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e128 : t.regs.rsp.toBitVec - 128#64 = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e136 : t.regs.rsp.toBitVec - 136#64 = s.regs.rsp.toBitVec + 32#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [twoMem, argsMem]
  rw [e112, e120, e128, e136]
  generalize hW : memRegion (t.regs.rsp.toBitVec - 168#64) 32 ∗
    (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗
      (TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 x.lxws ∗ R)) = W
  generalize hU : savedMem ra t = U
  generalize hM : memRegion (t.regs.rsp.toBitVec - 104#64) 72 = M4
  generalize hN : memRegion (t.regs.rsp.toBitVec - 168#64) 32 = N4 at hW
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have esp : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 176#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have esn : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 176 := by rw [esp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hst0 : StackAt (dd - 176) (s.regs.rsp.toBitVec - 8) := ConLecheX86.F2.Prove.Walk.GoM.stack_kid G.stk (j := 176) (by lia) hdd (by rw [esp])
  xrun hk
  generalize hA : ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ (((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rdx.toBitVec) ∗
    (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rdi.toBitVec))) = A4
  refine wpS_callR' (x := lvArgs x (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd)) (D := 8)
    (F := (U ∗ (M4 ∗ (A4 ∗ (N4 ∗ restMem x t.regs.r14.toBitVec t.regs.rsi.toBitVec x.top0 x.k0 x.c0)))) ∗ R)
    (by xtgt) cal.lv (by decide) (by decide) ?_ hal0 hdf ?_ ?_ ?_ ?_ ?_
  · show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8) 8 ∗ (WmLv.Mem _ s.regs.r15.toBitVec s.regs.r14.toBitVec (s.regs.rsp.toBitVec - 8) x.img x.vi x.gen x.ws x.lxws ∗ _)
    rw [esp, h14, h15, ← hW, ← sepConj_assoc (memRegion _ (dd - 168)), room_lv x t n1 hdd n2]
    exact Entails.of_eq (by ac_rfl)
  · refine ⟨lv_pre G _, hrcx, hrdi, ⟨x.E, hE⟩, ?_, ?_⟩
    · show (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd).toNat + cStackSlack ≤ x.lim.toNat
      have := G.slack
      lia
    · show (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd).toNat + 48 ≤ (s.regs.rsp.toBitVec - 8).toNat
      rw [esn]; lia
  · intro s1 _
    refine wpS_ex fun st1 => wpS_ex fun img1 => wpS_ex fun vi1 => wpS_ex fun gen1 => wpS_ex fun ws1 => wpS_ex fun lxws1 => wpS_pu fun hφ => ?_
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, -⟩ := hφ
    have hrun1 : instLPWTF2 memoAlways x.st x.ks x.us t.regs.rdi.toBitVec.toNat = some (s1.regs.rax.toBitVec.toNat, st1) := q1
    obtain ⟨-, hx1, hd1⟩ := ConLecheX86.F2.Prove.F5c.instLPWTF2_grows hP.ok.wf2 hP.lv (by rw [show x.st.decodeE _ = _ from hE]; rfl) hrun1
    obtain ⟨E1, hE1⟩ := Option.isSome_iff_exists.mp hd1
    have hr1 : s1.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 q2.wf hE1
    have hr1' : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = s1.regs.rax.toBitVec.toNat := by
      simp only [BitVec.toNat_setWidth]; lia
    refine wpS_conseq (M' := Satisfies (U ∗ (M4 ∗ (A4 ∗ (N4 ∗ ((memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗
      TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec img1 vi1 x.top0 x.k0 gen1 ws1 x.c0 lxws1) ∗ R)))))) (fun m1 hm1 => Satisfies.mono ?_ hm1) ?_
    · show memRegion (s.regs.rsp.toBitVec - 8) 8 ∗ (WmLv.Mem _ s.regs.r15.toBitVec s.regs.r14.toBitVec (s.regs.rsp.toBitVec - 8) img1 vi1 gen1 ws1 lxws1 ∗ _) ⊢ _
      rw [esp, h14, h15, room_lv x t n1 hdd n2]
      exact Entails.of_eq (by ac_rfl)
    rw [← hA]
    xrun hk
    refine wpS_callR' (x := ({ x.toArgs with st := st1, img := img1, vi := vi1, gen := gen1, ws := ws1, E := E1 } : Range.Args V)) (D := dd - 168)
      (d := dd - 176)
      (F := (U ∗ (M4 ∗ (A4 ∗ (N4 ∗ (LxCells t.regs.r14.toBitVec x.lxb lxws1 ∗ EnvCells t.regs.r14.toBitVec x.e))))) ∗ R)
      (by xtgt) (cal.range (dd - 176)) (by lia) (by lia) ?_ hal0 rfl ?_ ?_ ?_ ?_ hst0
    · show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 168)) (dd - 168) ∗ ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 ∗
        V.cells s.regs.r14.toBitVec vi1 ∗ Range.Cells s.regs.r14.toBitVec t.regs.rsi.toBitVec x.toArgs x.top0 x.k0 gen1 ws1 x.c0) ∗ _)
      have esd : s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 168) = t.regs.rsp.toBitVec - BitVec.ofNat 64 dd := by
        rw [hsp]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      rw [esd, h14, h15, hA]
      exact Entails.of_eq (by unfold TopMem; ac_rfl)
    · refine ⟨⟨q2, q3, hP.args.ext hx1, hrdx, htop, ?_, ?_, q6, hP.wbase, q7, ?_, ?_, ?_, fun _ => ?_⟩, 
        shutTop ({ x.toArgs with st := st1, img := img1, vi := vi1, gen := gen1, ws := ws1, E := E1 } : Range.Args V) _ (closed_ext hP.args hx1 hP.closed) _⟩
      · exact Nat.lt_of_le_of_lt (Nat.le_of_eq hr1') hr1
      · exact (congrArg st1.decodeE hr1').trans hE1
      · show 4816 + topRd ≤ x.lim.toNat
        lia
      · lia
      · show 32 ≤ (s.regs.rsp.toBitVec - 8).toNat
        rw [esn]; lia
      · show (s.regs.rsp.toBitVec - 8).toNat + 4816 + topRd ≤ dd - 176 + x.lim.toNat
        rw [esn]; lia
    · intro s2 _
      refine wpS_ex fun st2 => wpS_ex fun img2 => wpS_ex fun vi2 => wpS_ex fun tp => wpS_ex fun kk => wpS_ex fun gen2 => wpS_ex fun ws2 =>
        wpS_ex fun c2 => wpS_pu fun hφ => ?_
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hφ
      have hrun2 : revTop x.args s1.regs.rax.toBitVec.toNat st1 = some (s2.regs.rax.toBitVec.toNat, st2) := by
        unfold revTop; rw [Range.Args.size_args, ← hr1']; exact p1
      have hx2 := revTop_grows q2.wf (hP.args.ext hx1) hE1 hrun2
      have hD : Done x t s2.regs.rax.toBitVec.toNat st2 img2 vi2 gen2 ws2 lxws1 := by
        refine ⟨?_, p2, p3, by rw [← h14]; exact p4, ConLecheX86.F2.Prove.Walk.GoM.grow_trans q5.1 p5, Ext.trans hx1 hx2, p6, p7,
          q8.grow ⟨q2.wf2, p2.wf2, hx2⟩, q9⟩
        rw [hF]; unfold twoTop; rw [hrun1]; exact hrun2
      xrun hk
      xcut (.out st2 img2 vi2 tp kk gen2 ws2 c2 lxws1)
      · exact ⟨⟨hsp, h14, h15, rfl⟩, hD⟩
      · refine Satisfies.mono ?_ hm
        show memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 168)) (dd - 168) ∗ ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 ∗
          V.cells s.regs.r14.toBitVec vi2 ∗ Range.Cells s.regs.r14.toBitVec t.regs.rsi.toBitVec x.toArgs tp kk gen2 ws2 c2) ∗ _) ⊢ _
        have esd : s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 168) = t.regs.rsp.toBitVec - BitVec.ofNat 64 dd := by
          rw [hsp]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        have hj := frame_join t n1 hdd
        unfold argsMem at hj
        rw [e112, e120, e128, e136, hA, hM, hN] at hj
        rw [esd, h14, h15]
        unfold outMem
        rw [hU]
        refine entails_trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_left hj))
        unfold TopMem; ac_rfl
    · rintro ra' a s2 ⟨rfl, h1, h2, h3, -⟩ hm2
      refine Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h1.trans h14, h2.trans h15, h3, Kept.intro⟩, Satisfies.mono ?_ hm2⟩))
      rw [← sepConj_assoc]
      exact sepConj_mono_left (entails_anyHeap _)
    · refine ⟨?_, ?_, hwa, hra⟩
      · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1
        rw [h14, h15]; exact hsa.of_grow q5.1
      · show V.acc s.regs.r14.toBitVec vi1
        exact q4
  · rintro ra' a s1 ⟨h0, h1, h2, h3, -⟩ hm1
    refine Runs.done (Or.inl (Or.inr ⟨⟨h0, h1.trans h14, h2.trans h15, h3, Kept.intro⟩, Satisfies.mono ?_ hm1⟩))
    rw [← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _)
  · refine ⟨?_, ?_, hea, hwa, ?_, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec _
      rw [h14, h15]; exact hsa
    · show V.acc s.regs.r14.toBitVec _
      rw [h14]; exact hva
    · show StackArea _ (s.regs.rsp.toBitVec - 8)
      rw [esp]; exact G.area.below (n := 176) (by lia)
    · show LxAcc s.regs.r14.toBitVec _
      rw [h14]; exact hlx
  · exact hst0.mono (by lia) (by lia)

theorem r_frame {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) {dm dd : Nat} (cal : TopCal V dm) (x : TopArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (G : TopG V dm dd x t) (i : FCut V) : (fcuts dd x R ra t).Region ((topC V topFl dm dd).Outcome dd x R ra t) i :=
  match i with
  | .two => r_two hk cal x R ra t G
  | .out st' img' vi' tp kk gen' ws' c' lxws' => r_out hk x R ra t G st' img' vi' tp kk gen' ws' c' lxws'

/-- **Every run from `inst_lr__two` ends in an outcome of `topC`**, when the two walks one after the other are what `inst_lr` gives here. -/
theorem two_runs {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) {dm dd : Nat} (cal : TopCal V dm) (x : TopArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (G : TopG V dm dd x t) {s : MachineData} (hs : InF t s)
    (hF : topF x.ph x.ks x.us x.args t.regs.rdi.toBitVec.toNat x.st = twoTop x.ks x.us x.args t.regs.rdi.toBitVec.toNat x.st)
    (hm : s.dmem ⊨ twoMem dd x R ra t) : Runs (Kraken.Labels.label! "inst_lr__two") s ((topC V topFl dm dd).Outcome dd x R ra t) :=
  (fcuts dd x R ra t).runs_label (r_frame hk cal x R ra t G) .two rfl ⟨hs, hF⟩ hm

/-- **Every run from `inst_lr__out` ends in an outcome of `topC`**, when the answer in `rax` and the store are what `inst_lr` gives. -/
theorem out_runs {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) {dm dd : Nat} (cal : TopCal V dm) (x : TopArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (G : TopG V dm dd x t) {s : MachineData} (hs : InF t s) {st' : Store} {img' : StoreImg2} {vi' : V.Img} {tp kk : BitVec 64}
    {gen' : BitVec 32} {ws' : List (BitVec 64)} {c' : BitVec 64} {lxws' : List (BitVec 64)}
    (hD : Done x t s.regs.rax.toBitVec.toNat st' img' vi' gen' ws' lxws')
    (hm : s.dmem ⊨ outMem dd x R ra t img' vi' tp kk gen' ws' c' lxws') :
    Runs (Kraken.Labels.label! "inst_lr__out") s ((topC V topFl dm dd).Outcome dd x R ra t) :=
  (fcuts dd x R ra t).runs_label (r_frame hk cal x R ra t G) (.out st' img' vi' tp kk gen' ws' c' lxws') rfl ⟨hs, hD⟩ hm

end ConLecheX86.F2.Prove.Walk.LrTopWays
