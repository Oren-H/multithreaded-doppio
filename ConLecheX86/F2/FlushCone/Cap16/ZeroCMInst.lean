import ConLecheX86.F2.FlushCone.Cap16.ZeroInstJ
import ConLecheX86.F2.FlushCone.Cap16.PromoteDataCM
import ConLecheX86.F2.FlushCone.Cap16.FlushZero
import ConLecheX86.F2.Compose.PinSplitC16
import ConLecheX86.Hand.KeptTblArea
import ConLecheX86.Hand.Flush.ZeroSideE7Defs
import ConLecheX86.Hand.Flush.ZeroSideLXDefs
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.Flush.ZeroSideLX8Defs
import ConLecheX86.Hand.Flush.ZeroSidePWDefs

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.Prove.Cap16.ZeroSide (Area ZsArgsJ ZsArgsAccJ ZsArgsOKJ)
open ConLecheX86.F2.Flush.ZeroSide (ZsArgsF2 ZsArgsAccF2 ZsArgsOKF2)
open ConLecheX86.Hand.Flush.ZeroSideE7 (ZsArgsE7 ZsArgsAccE7 ZsArgsOKE7)
open ConLecheX86.Hand.Flush.ZeroSideLX (ZsArgsLX ZsArgsAccLX ZsArgsOKLX)
open ConLecheX86.Hand.Flush.ZeroSideLX8 (ZsArgsLX8 ZsArgsAccLX8 ZsArgsOKLX8)
open ConLecheX86.Hand.Flush.ZeroSidePW (ZsArgsPW ZsArgsAccPW ZsArgsOKPW)
open ConLecheX86.Hand.Flush.ZeroSideX2 (ZsArgsX2 ZsArgsAccX2 ZsArgsOKX2)

namespace ConLecheX86.F2.Prove.Cap16.PartZeroCM

open ConLecheX86.F2.Prove.Cap16.PartZero (M3W zeroSt M3Pure)
open ConLecheX86.F2.Prove.Cap16.Part119 (PromoData ghost)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.F2.Prove.F9.FlushInst (TiledW capViewCM theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.StepZero (ZsRestJ ZsRestF2 ZsRestE7 ZsRestLX ZsRestLX8 ZsRestPW)

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)

theorem wrOK_append [XHost] {a : BitVec 64} {n m : Nat} (h1 : WrOK a n) (h2 : WrOK (a + BitVec.ofNat 64 n) m) : WrOK a (n + m) := by
  intro j hj
  by_cases hjn : j < n
  · exact h1 j hjn
  · have h := h2 (j - n) (by lia)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show ((a.toNat + n % 2 ^ 64) % 2 ^ 64 + (j - n)) % 2 ^ 64 = (a.toNat + j) % 2 ^ 64 by rw [Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; lia] at h
    exact h

theorem longFront_len {l : List (BitVec 64)} {fv : List (BitVec 32)} (h : l.length = 18432) (hf : fv.length = 1024) :
    (l ++ ConLecheX86.F2.Prove.Ctx.pairs fv).length = 18944 := by rw [List.length_append, ConLecheX86.F2.Prove.Ctx.pairs_length, h, hf]

theorem longFront_at (S : BitVec 64) {l : List (BitVec 64)} (fv : List (BitVec 32)) (h : l.length = 18432) :
    ((S + 2490368#64) ↦₆₄* (l ++ ConLecheX86.F2.Prove.Ctx.pairs fv)) = (((S + 2490368#64) ↦₆₄* l) ∗ ((S + 2637824#64) ↦₆₄* ConLecheX86.F2.Prove.Ctx.pairs fv)) := by
  rw [ConLecheX86.WordArrays.pointsToWords64_append, h, show S + 2490368#64 + BitVec.ofNat 64 (8 * 18432) = S + 2637824#64 by rw [BitVec.add_assoc]; rfl]

theorem longFront_zero (S : BitVec 64) {l : List (BitVec 64)} {fv : List (BitVec 32)} (h : l.length = 18432) (hf : fv.length = 1024) :
    ((S + 2490368#64) ↦₆₄* List.replicate (l ++ ConLecheX86.F2.Prove.Ctx.pairs fv).length 0#64) =
      (((S + 2490368#64) ↦₆₄* List.replicate ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS 0#64) ∗ ((S + 2637824#64) ↦₆₄* List.replicate 512 0#64)) := by
  rw [longFront_len h hf, ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS_eq, show 18944 = 18432 + 512 from rfl, ← List.replicate_append_replicate, ConLecheX86.WordArrays.pointsToWords64_append,
    List.length_replicate, show S + 2490368#64 + BitVec.ofNat 64 (8 * 18432) = S + 2637824#64 by rw [BitVec.add_assoc]; rfl]

omit [XHost] in
/-- The kept answers about recursors and the heads that come back behind them are 135,168 words. -/
theorem rkHot_len {fe : ConLecheX86.Model.EnvV} {σ : ConLecheX86.Model.RState} {f : ConLecheX86.Hand.Kept.FrAsk.Img} (h : ConLecheX86.Hand.Kept.FrAsk.OK fe σ f) : (f.rk ++ f.hot).length = 135168 := by
  rw [List.length_append, h.rkTab.len, ConLecheX86.Hand.Kept.FrRk.RK_WORDS_eq, h.hots.2]; rfl

theorem endB_ge3 (hM : M.OK Lw) : 56623104 ≤ M.endB := by
  have hmem : (ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER, ConLecheX86.Hand.Prove.F0.CellsLayout.C_PLACES_BYTES) ∈
      ConLecheX86.F2.Prove.F0.LayoutMap.areas M := by
    unfold ConLecheX86.F2.Prove.F0.LayoutMap.areas ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas
    refine List.mem_append_left _ ?_
    repeat first | exact List.mem_cons_self | refine List.mem_cons_of_mem _ ?_
  exact Nat.le_trans (show 56623104 ≤ ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER + ConLecheX86.Hand.Prove.F0.CellsLayout.C_PLACES_BYTES by decide) (hM.inside _ hmem)

/-- A span inside the state block is writable. -/
theorem wrSpanOf {S B : BitVec 64} (hM : M.OK Lw)
    (hA : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B) (o n : Nat) (ho : o + n ≤ 4096) :
    WrOK (S + BitVec.ofNat 64 o) n :=
  WrOK.sub hA.1.2.1 o n ho

/-- The 64-bit word at an offset of the state block. -/
theorem wrWordOf {S B : BitVec 64} (hM : M.OK Lw)
    (hA : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B) (o : Nat) (ho : o + 8 ≤ 4096) :
    WrOK (S + BitVec.ofNat 64 o) 8 :=
  wrSpanOf M Lw hM hA o 8 ho

/-- The same word, read-only. -/
theorem rdWordOf {S B : BitVec 64} (hM : M.OK Lw)
    (hA : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B) (o : Nat) (ho : o + 8 ≤ 4096) :
    RdOK (S + BitVec.ofNat 64 o) 8 :=
  RdOK.of_wr (wrWordOf M Lw hM hA o ho)

def zsOf (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) : ZsArgsX2 :=
  let k := w.g.w.kept
  let c := w.g.o.2
  { xmap := ⟨k.x.mbase, k.x.slots⟩
    xrec := ⟨k.x.rbase, k.x.recs⟩
    pair := ⟨k.p.base, k.p.ws⟩
    rulet := ⟨k.rule.base, k.rule.ws⟩
    leqv := ⟨k.leqv.base, k.leqv.ws⟩
    inst := ⟨k.mem.base, k.mem.ws ++ k.mem.ws2⟩
    warea := k.walk
    wbase := k.wb
    gen := k.gen
    xrecTop := BitVec.ofNat 64 k.x.top
    xmapCount := BitVec.ofNat 64 k.x.count
    pnN := BitVec.ofNat 64 w.s.pst.parsed.size
    pnNext := BitVec.ofNat 64 w.s.pst.next
    arenaTop := BitVec.ofNat 64 w.img2.top
    arenaLimit := BitVec.ofNat 64 w.img2.limit
    flushN := c.flushN
    scrBase := BitVec.ofNat 64 (W.scr S B w.s w.g).toNat
    arenaEnd := c.arenaEnd
    xmapMask := BitVec.ofNat 64 ((k.x.n - 1) * 8)
    xrecLimit := BitVec.ofNat 64 k.x.rlim
    pairMask := BitVec.ofNat 64 ((k.p.n - 1) * 32)
    ruletMask := BitVec.ofNat 64 ((2 ^ k.rule.lg - 1) * 16)
    leqvMask := BitVec.ofNat 64 ((2 ^ k.leqv.lg - 1) * 16)
    instMask := k.mem.zmask
    t15 := ⟨k.l.base, k.l.ws⟩
    lbv := ⟨k.lbvB, k.lbv⟩
    localMask := BitVec.ofNat 64 ((2 ^ k.l.lg - 1) * 32)
    t2m := ⟨k.t2m.base, k.t2m.slots⟩
    t1m := ⟨k.t1m.base, k.t1m.slots⟩
    t2mMask := BitVec.ofNat 64 ((k.t2m.n - 1) * 8)
    t1mMask := BitVec.ofNat 64 ((k.t1m.n - 1) * 8)
    t2mCount := BitVec.ofNat 64 k.t2m.count
    t1mCount := BitVec.ofNat 64 k.t1m.count
    lpuWs := k.mem.fr.lpu.ws
    lpuCount := k.mem.fr.lpu.cw
    lxP := ConLecheX86.Hand.Kept.FrLx.lxBase S
    lxWs := k.mem.fr.lx.lxws
    wscWs := k.mem.fr.wsc.ws
    llqWs := k.mem.fr.llq.ws
    appOld := BitVec.ofNat 64 (w.img2.limit - 3)
    lpu2Ws := k.mem.fr.lpu.ws2
    lpu2Count := k.mem.fr.lpu.cw2
    pwmP := k.mem.fr.pwm.base
    pwmWs := k.mem.fr.pwm.slots
    pwmCount := BitVec.ofNat 64 k.mem.fr.pwm.count
    longWs := k.mem.ws3 ++ ConLecheX86.F2.Prove.Ctx.pairs k.mem.fr.ctx.fv
    maskWs := k.mem.fr.xs.mask
    ctxTop := k.mem.fr.ctx.top
    askP := k.mem.fr.ask.base
    askWs := k.mem.fr.ask.ws
    rkWs := k.mem.fr.ask.rk ++ k.mem.fr.ask.hot
    nq := k.mem.fr.later.n
    nqA := k.mem.fr.later.sum
    x2b := k.x.base2
    spWs := k.rule.spare }

/-- **`ZeroCMJ.tie_top` at this ghost**: the arena's top word is the promoted image's top. -/
theorem zsOf_arenaTop (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) :
    (zsOf M F11 Front Lw L W S B d s' g' w).arenaTop = BitVec.ofNat 64 w.img2.top := rfl

/-- **`ZeroCMJ.tie_lim`**: its limit word is the promoted image's limit. -/
theorem zsOf_arenaLimit (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) :
    (zsOf M F11 Front Lw L W S B d s' g' w).arenaLimit = BitVec.ofNat 64 w.img2.limit := rfl

/-- **`ZeroCMJ.tie_scr`**: its scratch base is the bvar view's. -/
theorem zsOf_scrBase (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) :
    (zsOf M F11 Front Lw L W S B d s' g' w).scrBase = BitVec.ofNat 64 (W.scr S B w.s w.g).toNat := rfl

/-- **`ZeroCMJ.sz` at this instance**: the state after the zero step is the retop to `S_SCR_BASE` with the
capacity `S_ARENA_END`, as `ZeroStepCM` asks. It does not depend on which
walk case the call took. -/
noncomputable def szOf (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) : St L2 :=
  zeroSt g'.o.2.scrBase.toNat g'.o.2.arenaEnd.toNat s'

/-- **`ZeroCMJ.acc_of` at this instance**: every access fact `zsCJ` asks for, from the view's own.

The eight areas come from `keptAccW`, which holds a `WrOK` for each table's
words at its base, in the ghost's own terms (`xmap.n` is `8 * |slots|` by `rfl`, and so on); the thirty state
words come from the region fact by `wrWordOf`. Two hypotheses are the view's, from `KeptOKW` (`walkLen`,
`lbvLen`); the INST area's write permission is the kept memo tables' (`keptAccW`'s last conjunct `MemAcc`, its first part `TblAcc`) at
their place `hgeo` (`KeptMore.mem`). PWM's table is the fifth tenant's write grant (`FrPwm.Acc`); its base word
is read and its count word written in the state block. LONGV's is `LongAcc`'s, at the table's length `hl3`. -/
theorem accOf (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (hM : M.OK Lw)
    (hA : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B)
    (hK : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B w.g.w.kept)
    (hwalk : w.g.w.kept.walk.length = ConLecheX86.Prove.Walk.aWords)
    (hlbv : w.g.w.kept.lbv.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (hlen1 : w.g.w.kept.t1m.slots.length = w.g.w.kept.t1m.n)
    (hlen2 : w.g.w.kept.t2m.slots.length = w.g.w.kept.t2m.n)
    (hgeo : ConLecheX86.F2.Prove.Kept.MemoTable.TblGeom w.g.w.kept.mem)
    (hlxn : w.g.w.kept.mem.fr.lx.lxws.length = ConLecheX86.Hand.Lx.lxWordsN)
    (hl3 : w.g.w.kept.mem.ws3.length = 18432) (hlf : w.g.w.kept.mem.fr.ctx.fv.length = 1024) (hrkh : (w.g.w.kept.mem.fr.ask.rk ++ w.g.w.kept.mem.fr.ask.hot).length = 135168) :
    ZsArgsAccX2 (zsOf M F11 Front Lw L W S B d s' g' w) S := by
  obtain ⟨hx, hr2, hp, hru, hle, hwb, hwf, -, -, hl, hlb, hs1, hs2, hmem⟩ := hK
  have hr := hr2.1
  have hF : ConLecheX86.Hand.Kept.FrLpu.Acc S w.g.w.kept.mem.fr.lpu := hmem.2.1
  have hX : ConLecheX86.Hand.Kept.FrLx.Acc S w.g.w.kept.mem.fr.lx := hmem.2.2.1
  have hWs : ConLecheX86.Hand.Kept.FrWsc.Acc S w.g.w.kept.mem.fr.wsc := hmem.2.2.2.1
  have hLq : ConLecheX86.Hand.Kept.FrLlq.Acc S w.g.w.kept.mem.fr.llq := hmem.2.2.2.2.1
  have hPw : ConLecheX86.Hand.Kept.FrPwm.Acc S w.g.w.kept.mem.fr.pwm := hmem.2.2.2.2.2.1
  have hXs : ConLecheX86.Hand.Kept.FrXs.Acc S w.g.w.kept.mem.fr.xs := hmem.2.2.2.2.2.2.1
  have hAs : ConLecheX86.Hand.Kept.FrAsk.Acc S w.g.w.kept.mem.fr.ask := hmem.2.2.2.2.2.2.2.2.1
  have hrkA : WrOK (S + 56623104#64) (8 * (w.g.w.kept.mem.fr.ask.rk ++ w.g.w.kept.mem.fr.ask.hot).length) := by
    rw [hrkh]
    exact hA.1.2.2.2.1
  refine ⟨?_, hA.1.2.1, hru.2, hr2.2⟩
  refine ⟨?_, hPw.tbl, rdWordOf M Lw hM hA 1576 (by decide), wrWordOf M Lw hM hA 1584 (by decide), ?_, hXs.2.2,
    wrWordOf M Lw hM hA 3672 (by decide), hAs.1, rdWordOf M Lw hM hA 3688 (by decide), hrkA,
    fun j hj => hA.1.2.2.2.2.1 j (by lia), (by have h := WrOK.sub hA.1.2.2.2.2.1 8 8 (by decide); rwa [BitVec.add_assoc] at h)⟩
  rotate_left
  · show WrOK (S + 2490368#64) (8 * (w.g.w.kept.mem.ws3 ++ ConLecheX86.F2.Prove.Ctx.pairs w.g.w.kept.mem.fr.ctx.fv).length)
    rw [longFront_len hl3 hlf]
    exact wrOK_append (n := 147456) (m := 4096) hmem.1.2.2.1.1 (by rw [BitVec.add_assoc]; exact hmem.2.2.2.2.2.2.2.1.2.2.2)
  refine ⟨?_, hWs.tbl, hLq.tbl, wrWordOf M Lw hM hA 88 (by decide), hF.tbl2, hF.cnt2⟩
  refine ⟨?_, ?_, hX.1.2.1⟩
  rotate_left
  · show WrOK (ConLecheX86.Hand.Kept.FrLx.lxBase S) (8 * w.g.w.kept.mem.fr.lx.lxws.length)
    rw [hlxn]; exact hX.1.1
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · exact hF.tbl
  · exact hF.cnt
  refine ⟨⟨⟨hx, hr, hp, hru.1, hle, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show WrOK w.g.w.kept.mem.base (8 * (w.g.w.kept.mem.ws ++ w.g.w.kept.mem.ws2).length)
    exact ConLecheX86.Hand.KeptTblArea.acc_join hmem.1 hgeo
  · show WrOK w.g.w.kept.wb (8 * ConLecheX86.Prove.Walk.aWords)
    rw [← hwalk]; exact hwb
  · exact wrSpanOf M Lw hM hA 532 4 (by decide)
  all_goals first
    | exact wrWordOf M Lw hM hA _ (by decide)
    | exact rdWordOf M Lw hM hA _ (by decide)
    | (show WrOK w.g.w.kept.l.base _; exact hl)
    | (show WrOK w.g.w.kept.lbvB (8 * w.g.w.kept.lbv.length)
       rw [hlbv]; exact hlb.2.2)
    | (show WrOK w.g.w.kept.t2m.base (8 * w.g.w.kept.t2m.slots.length)
       rw [hlen2]; exact hs2)
    | (show WrOK w.g.w.kept.t1m.base (8 * w.g.w.kept.t1m.slots.length)
       rw [hlen1]; exact hs1.1)

section
variable {RVt : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promoteT : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}

theorem accOfP (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (t : MachineData) (hM : M.OK Lw)
    (hp : M3Pure (theFlushCM M F11 Front Lw L DF) W RVt (dataCM M F11 Front Lw L scan) promoteT S B s' g' w)
    (hacc : ConLecheX86.Prove.F9.Decl.AccD (ICM M F11 Front Lw L) S B d)
    (hS : t.regs.r14.toBitVec = S) :
    ZsArgsAccX2 (zsOf M F11 Front Lw L W S B d s' g' w) t.regs.r14.toBitVec := by
  have hA : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B := hacc.1
  have hvq := hp.2.2.2.2.2.2.1
  have hrep := hvq.1.1
  rw [hS]
  exact accOf M F11 Front Lw L W S B d s' g' w hM hA ((hvq.1.2.1 hA).2.2.2)
    hrep.2.2.2.2.1.walkLen hrep.2.2.2.2.1.lbvLen hrep.2.2.2.2.1.krel.t12.side1.ok.len
    hrep.2.2.2.2.1.krel.t12.side2.ok.len
    (ConLecheX86.F2.Prove.Kept.MemoTable.TblOK.geom hrep.2.2.2.2.2.mem.1.1)
    hrep.2.2.2.2.2.mem.2.2.1.1
    (ConLecheX86.F2.Prove.Kept.MemoTable.LongOK.len
      (ConLecheX86.F2.Prove.Kept.MemoTable.TblOK.long hrep.2.2.2.2.2.mem.1.1))
    hrep.2.2.2.2.2.mem.2.2.2.2.2.2.2.1.2.2.2.len
    (rkHot_len hrep.2.2.2.2.2.mem.2.2.2.2.2.2.2.2.1)

end

section
variable {F : FlushI (ICM M F11 Front Lw L)} {RV : RehashView2 (ICM M F11 Front Lw L) F W}
  {D : PromoData (ICM M F11 Front Lw L)}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}

theorem lenOf (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (hp : M3Pure F W RV D promote S B s' g' w) :
    w.img2.us.length = (ghost W RV D S B w.s w.g w.img' w.gg w.lo).pl := by
  obtain ⟨-, -, -, -, -, hpost, -⟩ := hp
  obtain ⟨-, -, -, -, -, -, -, -, harena, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcap, -⟩ := hpost
  exact harena.len.trans hcap

end

def zeroKeptOf (k : ConLecheX86.F2.Prove.View.KeptW) (gw : BitVec 32) (aw : List (BitVec 64)) :
    ConLecheX86.F2.Prove.View.KeptW :=
  { k with
    x := { k.x with
      slots := List.replicate k.x.slots.length 0#64
      recs := List.replicate k.x.recs.length 0#64
      top := 1
      count := 0
      m2 := ∅
      off2 := false }
    p := { k.p with ws := List.replicate k.p.ws.length 0#64 }
    rule := { k.rule with ws := List.replicate k.rule.ws.length 0#64, spare := List.replicate k.rule.spare.length 0#64 }
    leqv := { k.leqv with ws := List.replicate k.leqv.ws.length 0#64 }
    l := { k.l with ws := List.replicate k.l.ws.length 0#64 }
    lbv := List.replicate k.lbv.length 0#64
    gen := gw
    walk := aw
    t1m := { k.t1m with count := 0, slots := List.replicate k.t1m.slots.length 0#64 }
    t2m := { k.t2m with count := 0, slots := List.replicate k.t2m.slots.length 0#64 }
    mem := ConLecheX86.F2.Prove.Kept.MemoTable.zeroImg k.mem }

def gzOf (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)) :
    DG (theOuterCM F11 Front M Lw) :=
  { g' with
    o := (g'.o.1, { g'.o.2 with flushN := g'.o.2.flushN + 1#64 })
    w := { g'.w with
      img := ConLecheX86.F2.Prove.Cap16.ZeroJoin.afterImg w.img2
        w.sus
        g'.o.2.scrBase.toNat g'.o.2.arenaEnd.toNat
      kept := zeroKeptOf g'.w.kept gw aw } }

theorem gzOf_lo (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)) (lo : BitVec 64)
    (h : (ICM M F11 Front Lw L).LoOK g' lo) :
    (ICM M F11 Front Lw L).LoOK (gzOf M F11 Front Lw L S B d s' g' w gw aw) lo := h

/-- The arena after the step has the promoted words and the scratch words, in that order. -/
theorem gzOf_img_ws (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)) :
    (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us =
      w.img2.us ++ w.sus := rfl

section
variable {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}

theorem stepOf (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64))
    (hp : M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    ConLecheX86.F2.Prove.Cap16.PartZero.ZeroStepCM s' g'
      (szOf M F11 Front Lw L S B d s' g' w) (gzOf M F11 Front Lw L S B d s' g' w gw aw) := by
  obtain ⟨-, hafter, hT, -, -, hpost, hvq, -⟩ := hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htop, -, -, -, hok, -⟩ := hpost
  have hs : s' = ConLecheX86.F2.Prove.Cap16.PartStep.afterSt w.s w.g.o.2.promoTop.toNat w.st2 w.rho :=
    congrArg Prod.fst hafter
  have hg : g' = ConLecheX86.F2.Prove.Cap16.PartStep.afterG w.g
      (ConLecheX86.F2.Prove.Cap16.DataCM.wOfCM M F11 Front Lw S B w.s w.g w.img2 w.vi2 w.e2 w.st2) w.st2.top :=
    congrArg Prod.snd hafter
  have hT' : TiledW (capViewCM F11 Front M Lw) w.s w.g := hT
  subst hs
  subst hg
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hok.wf2, ?_, ?_, ?_, rfl, ?_, rfl⟩
  · show w.st2.top ≤ w.g.o.2.scrBase.toNat
    exact Nat.le_trans htop (Nat.le_of_eq hT'.pl_sb)
  · show w.g.o.2.scrBase.toNat ≤ w.g.o.2.arenaEnd.toNat
    exact Nat.le_trans hT'.sb_cap hvq.2.1.1
  · show w.g.o.2.arenaEnd.toNat ≤ 2 ^ 32
    exact Nat.le_trans hvq.2.1.2 (by decide)
  ·
    intro u hu
    show (w.img2.us ++ w.sus).getD u 0 = w.img2.us.getD u 0
    change u < (BitVec.ofNat 64 w.st2.top).toNat at hu
    have h2 := hok.wf2.top_two
    have hle := hok.wf2.top_le
    have hcap := hok.wf2.cap_le
    have hlen := hok.arena.len
    have hpt : (BitVec.ofNat 64 w.st2.top).toNat = w.st2.top := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
    rw [hpt] at hu
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by lia)]

end

/-- **`ZeroCMJ.rest` at this instance.** Twenty-four cells and three pure cells, in `VPCM`'s order:
* the H area;
* of the kept tables, every word the zero side does not touch -- the X-map's shift (568) and limit (584), the
  PAIR's shift (600), T15's shift (664) and generation word (528), the two `DCells` shift words (616, 632), the
  five intern-run words (448, 456, 464, 472, 480), the limb space and the two boolean words;
* the fuel and tower words;
* `ro`, the outer parts less the two pin words;
* of the kept memo tables, the four words the zero side does not touch (3584, 3592, 3600, 3608), the tag bytes of the
  first two tables with their two index masks (`MemoTable.tagCells`), and the
  level-parameter table's two dictionaries (the free range's first tenant; the zero side writes its two count
  words and its two tables only), the pairs' second home (the ninth tenant), the entries of the questions asked later (the tenth; the zero side writes their number and the account), and the head machine's words (the sixth tenant, `FrXs`), which the zero side leaves;
* of the cap words, the six the zero side does not touch (2056, 2064, 2072, 2080, 2088, 2184);
* the view's two pure cells, `CapPureM` and `PureW`.
Every other cell of `VPCM` is in `ZsRestJ`. -/
def restOf (ro : SepProp) (S B : BitVec 64) (d : DeclImg) (s' : St L2)
    (g' : DG (theOuterCM F11 Front M Lw)) (w : M3W (ICM M F11 Front Lw L)) : SepProp :=
  ⌜ConLecheX86.Hand.Kept.FrLx.Tie S w.g.w.kept.mem.fr.lx⌝ ∗
  ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) w.g.w.hs ∗
    ((S + 568#64) ↦₆₄ w.g.w.kept.x.mark) ∗
    ((S + 584#64) ↦₆₄ BitVec.ofNat 64 w.g.w.kept.x.limit) ∗
    ((S + 600#64) ↦₆₄ BitVec.ofNat 64 (59 - w.g.w.kept.p.lg)) ∗
    ((S + 664#64) ↦₆₄ BitVec.ofNat 64 (59 - w.g.w.kept.l.lg)) ∗
    ((S + 528#64) ↦₃₂ BitVec.ofNat 32 w.g.w.kept.l.gen) ∗
    ((S + 616#64) ↦₆₄ BitVec.ofNat 64 (60 - w.g.w.kept.rule.lg)) ∗
    ((S + 632#64) ↦₆₄ BitVec.ofNat 64 (60 - w.g.w.kept.leqv.lg)) ∗ ((S + 56098816#64) ↦₆₄* w.g.w.kept.leqv.spare) ∗
    ((S + 448#64) ↦₆₄ w.g.w.kept.irTop) ∗ ((S + 456#64) ↦₆₄ w.g.w.kept.irK) ∗
    ((S + 464#64) ↦₃₂ w.g.w.kept.irOne) ∗
    ((S + 472#64) ↦₆₄ w.g.w.kept.ilTop) ∗ ((S + 480#64) ↦₆₄ w.g.w.kept.ilK) ∗
    ((S + 3840#64) ↦₆₄ w.g.w.kept.irK48) ∗
    ((S + 3584#64) ↦₆₄ w.g.w.kept.mem.slot) ∗ ((S + 3592#64) ↦₆₄ w.g.w.kept.mem.mask) ∗
    ((S + 3600#64) ↦₆₄ w.g.w.kept.mem.mask2) ∗ ((S + 3608#64) ↦₆₄ w.g.w.kept.mem.base2) ∗
    ConLecheX86.F2.Prove.Kept.MemoTable.tagCells S w.g.w.kept.mem ∗
    ConLecheX86.Hand.Kept.FrLpu.dictCells S w.g.w.kept.mem.fr.lpu ∗
    ConLecheX86.Hand.Kept.FrLpu.dict2Cells S w.g.w.kept.mem.fr.lpu ∗
    ConLecheX86.F2.Prove.Walk.Wn.NumCells S w.g.w.kept.mem.num.1 ∗
    ConLecheX86.Hand.Kept.WkTab.doorCells S ∗
    ConLecheX86.Hand.Kept.FrXs.cntCells S w.g.w.kept.mem.fr.xs ∗ ConLecheX86.Hand.Kept.HmW.cells S w.g.w.kept.mem.fr.xs.w ∗ ConLecheX86.Hand.Kept.FrXs.stkCells S w.g.w.kept.mem.fr.xs ∗
    ConLecheX86.Hand.Kept.FrCtx.tabCells S w.g.w.kept.mem.fr.ctx ∗ ConLecheX86.Hand.Kept.FrHome.cells S w.g.w.kept.mem.fr.home ∗ ((S + 58265680#64) ↦₆₄ w.g.w.kept.mem.fr.later.cnt) ∗ X86WP.Heap.pointsToWords32 (S + 58720320#64) w.g.w.kept.mem.fr.later.ws ∗ ((S + 3888#64) ↦₃₂ w.g.w.kept.mem.fr.len) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) w.g.w.kept.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S w.g.w.kept.bt w.g.w.kept.bf ∗
    ((S + 1512#64) ↦₆₄ BitVec.ofNat 64 (61 - w.g.w.kept.t2m.lg)) ∗
    ((S + 1528#64) ↦₆₄ BitVec.ofNat 64 w.g.w.kept.t2m.limit) ∗
    ((S + 1552#64) ↦₆₄ BitVec.ofNat 64 (61 - w.g.w.kept.t1m.lg)) ∗
    ((S + 1568#64) ↦₆₄ BitVec.ofNat 64 w.g.w.kept.t1m.limit) ∗
    X86WP.Heap.pointsToWords32 w.g.w.kept.t1m.bbase w.g.w.kept.t1m.bits ∗
    ConLecheX86.Prove.F7.FuelCell S w.g.phi ∗ ConLecheX86.Prove.F7.TowerCell S false ∗
    ro ∗
    ((S + 2056#64) ↦₆₄ w.g.o.2.scrMark) ∗ ((S + 2064#64) ↦₆₄ w.g.o.2.tappMark) ∗
    ((S + 2072#64) ↦₆₄ w.g.o.2.tlamMark) ∗ ((S + 2080#64) ↦₆₄ w.g.o.2.tpiMark) ∗
    ((S + 2088#64) ↦₆₄ w.g.o.2.tgenMark) ∗ ((S + 2184#64) ↦₆₄ w.g.o.2.small) ∗
    ⌜ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw w.s w.g.o.2⌝ ∗
    ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B w.s w.g⌝

omit [XHost] in
/-- The first tenant's second count word at `S + W_LPUD + LPUD2_N`, in the contract's form (`S + oLpud2N`). -/
theorem cnt2_at (S : BitVec 64) : S + 276824832#64 = S + BitVec.ofNat 64 ConLecheX86.Hand.Kept.FrLpu.cnt2Off := rfl

omit [XHost] in
theorem frWsc_cells_at (S : BitVec 64) (f : ConLecheX86.Hand.Kept.FrWsc.Img) :
    ConLecheX86.Hand.Kept.FrWsc.cells S f = ((S + 37748736#64) ↦₆₄* f.ws) := rfl

omit [XHost] in
theorem frLlq_cells_at (S : BitVec 64) (f : ConLecheX86.Hand.Kept.FrLlq.Img) :
    ConLecheX86.Hand.Kept.FrLlq.cells S f = ((S + 520093696#64) ↦₆₄* f.ws) := rfl

omit [XHost] in
theorem frPwm_cells_zero (S : BitVec 64) (f : ConLecheX86.Hand.Kept.FrPwm.Img) :
    ConLecheX86.Hand.Kept.FrPwm.cells S (ConLecheX86.Hand.Kept.FrPwm.zero f) =
      (((S + 1576#64) ↦₆₄ f.base) ∗ ((S + 1584#64) ↦₆₄ 0#64) ∗
        (f.base ↦₆₄* List.replicate f.slots.length 0#64)) :=
  (ConLecheX86.Hand.Kept.FrPwm.cells_zs_post S f).symm

omit [XHost] in
theorem frXs_cells_at (S : BitVec 64) (f : ConLecheX86.Hand.Kept.FrXs.Img) :
    ConLecheX86.Hand.Kept.FrXs.cells S f =
      ((ConLecheX86.Hand.Kept.FrXs.cntCells S f ∗ ((S + 2850816#64) ↦₆₄* f.mask) ∗ ConLecheX86.Hand.Kept.HmW.cells S f.w) ∗ ConLecheX86.Hand.Kept.FrXs.stkCells S f) := rfl

omit [XHost] in
/-- The seventh tenant's cells are the open context's count word `S_CTX_TOP`, which the zero side sets to 0, and what it
leaves: the word `S_CTX_LOW` and the entries. -/
theorem frCtx_cells_at (S : BitVec 64) {f : ConLecheX86.Hand.Kept.FrCtx.Img} (h : f.fv.length = 1024) :
    ConLecheX86.Hand.Kept.FrCtx.cells S f = (((S + 3672#64) ↦₆₄ f.top) ∗ ConLecheX86.Hand.Kept.FrCtx.tabCells S f ∗ ((S + 2637824#64) ↦₆₄* ConLecheX86.F2.Prove.Ctx.pairs f.fv)) := by
  rw [← ConLecheX86.F2.Prove.Ctx.FvCells_pairs h]; rfl

omit [XHost] in
/-- The seventh tenant's cells after the zero side. -/
theorem frCtx_cells_zero (S : BitVec 64) (f : ConLecheX86.Hand.Kept.FrCtx.Img) :
    ConLecheX86.Hand.Kept.FrCtx.cells S (ConLecheX86.Hand.Kept.FrCtx.zero f) =
      (((S + 3672#64) ↦₆₄ 0#64) ∗ ConLecheX86.Hand.Kept.FrCtx.tabCells S f ∗ ((S + 2637824#64) ↦₆₄* List.replicate 512 0#64)) := by
  rw [← ConLecheX86.F2.Prove.Ctx.FvCells_zero]; rfl

omit [XHost] in
/-- The eighth tenant's cells are the base word `S_ASK_BASE`, the table of the states met before at its value, and at `S + W_RK` the kept answers about recursors with the
heads that come back right behind them: one run of words. -/
theorem frAsk_cells_at (S : BitVec 64) {f : ConLecheX86.Hand.Kept.FrAsk.Img} (h : f.rk.length = 131072) :
    ConLecheX86.Hand.Kept.FrAsk.cells S f = (((S + 3688#64) ↦₆₄ f.base) ∗ (f.base ↦₆₄* f.ws) ∗ ((S + 56623104#64) ↦₆₄* (f.rk ++ f.hot))) := by
  rw [ConLecheX86.WordArrays.pointsToWords64_append, h, show S + 56623104#64 + BitVec.ofNat 64 (8 * 131072) = S + 57671680#64 by rw [BitVec.add_assoc]; rfl]
  rfl

omit [XHost] in
/-- The eighth tenant's cells after the zero side. -/
theorem frAsk_cells_zero (S : BitVec 64) {f : ConLecheX86.Hand.Kept.FrAsk.Img} (h : f.rk.length = 131072) :
    ConLecheX86.Hand.Kept.FrAsk.cells S (ConLecheX86.Hand.Kept.FrAsk.zero f) =
      (((S + 3688#64) ↦₆₄ f.base) ∗ (f.base ↦₆₄* List.replicate f.ws.length 0#64) ∗ ((S + 56623104#64) ↦₆₄* List.replicate (f.rk ++ f.hot).length 0#64)) := by
  rw [frAsk_cells_at S (f := ConLecheX86.Hand.Kept.FrAsk.zero f) (by show (List.replicate f.rk.length 0#64).length = _; rw [List.length_replicate, h]), List.length_append,
    ← List.replicate_append_replicate]
  rfl

omit [XHost] in
/-- The zero side leaves the numbered walk's counter and table alone. -/
theorem num_zero (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    (ConLecheX86.F2.Prove.Kept.MemoTable.zeroImg m).num = m.num := rfl

omit [XHost] in
/-- The third kept table's words after the zero side: `LONG_WORDS` zero words. The number stays a name. -/
theorem ws3_zero (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    (ConLecheX86.F2.Prove.Kept.MemoTable.zeroImg m).ws3 =
      List.replicate ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS 0#64 := rfl

/-- The zero side leaves the tag bytes and the two index masks alone: the zeroed field's are the field's. -/
theorem tag_zero (S : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    ConLecheX86.F2.Prove.Kept.MemoTable.tagCells S (ConLecheX86.F2.Prove.Kept.MemoTable.zeroImg m) =
      ConLecheX86.F2.Prove.Kept.MemoTable.tagCells S m := rfl

set_option maxRecDepth 100000 in
theorem vpOf_eq (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) :
    (dataCM M F11 Front Lw L scan).VP S B w.s w.g =
      (((ConLecheX86.F2.Prove.Kept.SecondX.X2HeldIs S w.g.w.kept.x.base2 w.g.w.kept.x.off2 w.g.w.kept.x.m2 ∗ ((S + 56098816#64) ↦₆₄* w.g.w.kept.rule.spare)) ∗
          ZsRestPW (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgsPW S) ∗
        restOf M F11 Front Lw L
          (ConLecheX86.F2.Compose.PinSplitC16.rest F11 Front S B w.s w.g.o.1) S B d s' g' w) := by
  show ConLecheX86.F2.Prove.Cap16.DataCM.VPCM M F11 Front Lw S B w.s w.g = _
  by_cases hq : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B w.s w.g
  rotate_left
  · simp only [ConLecheX86.F2.Prove.Cap16.DataCM.VPCM, restOf, eq_false hq, pure_false_sepConj,
      sepConj_pure_false]
  have hgeo := ConLecheX86.F2.Prove.Kept.MemoTable.TblOK.geom hq.1.2.2.2.2.2.mem.1.1
  have hrk : w.g.w.kept.mem.fr.ask.rk.length = 131072 := hq.1.2.2.2.2.2.mem.2.2.2.2.2.2.2.2.1.rkTab.len.trans ConLecheX86.Hand.Kept.FrRk.RK_WORDS_eq
  have hl3 := ConLecheX86.F2.Prove.Kept.MemoTable.LongOK.len (ConLecheX86.F2.Prove.Kept.MemoTable.TblOK.long hq.1.2.2.2.2.2.mem.1.1)
  have hlf : w.g.w.kept.mem.fr.ctx.fv.length = 1024 := hq.1.2.2.2.2.2.mem.2.2.2.2.2.2.2.1.2.2.2.len
  simp only [ConLecheX86.F2.Prove.Cap16.DataCM.VPCM]
  rw [ConLecheX86.F2.Compose.PinSplitC16.split_eq F11 Front S B w.s w.g.o.1]
  simp only [← ConLecheX86.Hand.KeptTblArea.tblArea_join hgeo,
    ConLecheX86.F2.Prove.View.irTailW, ConLecheX86.F2.Prove.Kept.MemoTable.tblAll,
    ConLecheX86.F2.Prove.Kept.MemoTable.tblCells, ConLecheX86.F2.Prove.Kept.MemoTable.tbl1Cells,
    ConLecheX86.F2.Prove.Kept.MemoTable.tbl2Cells, ConLecheX86.F2.Prove.Kept.MemoTable.tbl3Cells, ConLecheX86.F2.Prove.Kept.MemoTable.tblRest,
    ConLecheX86.F2.Prove.Kept.MemoTable.frCells, ConLecheX86.Hand.Kept.FrLpu.cells,
    ConLecheX86.Hand.Kept.FrLx.cells, ConLecheX86.Hand.Kept.FrLpu.dictCells,
    ConLecheX86.Hand.Kept.FrLpu.cells1, ConLecheX86.Hand.Kept.FrLpu.cells2,
    ConLecheX86.Hand.Kept.FrLpu.dict2Cells, ← cnt2_at, ← ConLecheX86.Hand.Kept.FrLpu.tbl2_addr,
    ConLecheX86.Hand.Flush.ZeroSideLX8.oLpu2Tbl, ConLecheX86.Hand.Flush.ZeroSideLX8.oLpud2N,
    ← ConLecheX86.Hand.Kept.FrLpu.cnt_addr, ← ConLecheX86.Hand.Kept.FrLpu.tbl_addr, sepConj_emp,
    ZsRestPW, frXs_cells_at, frCtx_cells_at S hlf, longFront_at S _ hl3, ConLecheX86.Hand.Flush.ZeroSidePW.oCtxTop, frAsk_cells_at S hrk, ConLecheX86.Hand.Flush.ZeroSidePW.oAskBase, ConLecheX86.Hand.Flush.ZeroSidePW.oRk, ConLecheX86.Hand.Flush.ZeroSidePW.oNq, ConLecheX86.Hand.Flush.ZeroSidePW.oNqA, ConLecheX86.Hand.Kept.FrLater.cells, ConLecheX86.Hand.Kept.FrPwm.cells_def, ConLecheX86.Hand.Flush.ZeroSidePW.oPwmBase,
    ConLecheX86.Hand.Flush.ZeroSidePW.oPwmCount, ConLecheX86.Hand.Flush.ZeroSidePW.oLongv, ConLecheX86.Hand.Flush.ZeroSidePW.oFmask,
    ZsRestLX8, frWsc_cells_at, frLlq_cells_at, ConLecheX86.Hand.Flush.ZeroSideE8.oWsc,
    ConLecheX86.Hand.Flush.ZeroSideE8.oLlq,
    ZsRestLX, ConLecheX86.Hand.Lx.LxCells, ConLecheX86.Hand.Lx.oLxBase,
    ConLecheX86.Hand.Flush.ZeroSideLX.oLxBase, ConLecheX86.Hand.Kept.FrLx.lxBase,
    ZsRestE7, ConLecheX86.Hand.Flush.ZeroSideE7.oLpuTbl, ConLecheX86.Hand.Flush.ZeroSideE7.oLpudN,
    ConLecheX86.F2.Prove.Cap16.DataCM.keptRestW,
    ConLecheX86.F2.Prove.Cap16.DataCM.capRest,
    ConLecheX86.F2.Compose.PinSplitC16.pnN, ConLecheX86.F2.Compose.PinSplitC16.pnNext,
    ConLecheX86.Prove.Kept.XCells, ConLecheX86.Prove.Kept.PairCells, ConLecheX86.Prove.Kept.LGCells,
    ConLecheX86.Prove.Kept.LCells, ConLecheX86.Prove.Kept.DCells,
    ConLecheX86.Prove.F5.Read.LbvImg.cells, ConLecheX86.Prove.F5.Read.sLbvBase,
    ConLecheX86.Prove.View.oRuleB, ConLecheX86.Prove.View.oRuleM, ConLecheX86.Prove.View.oRuleS,
    ConLecheX86.Prove.View.oLeqvB, ConLecheX86.Prove.View.oLeqvM, ConLecheX86.Prove.View.oLeqvS,
    ConLecheX86.Model.Layout.S_SCR_MARK, ConLecheX86.Model.Layout.S_TAPP_MARK,
    ConLecheX86.Model.Layout.S_TLAM_MARK, ConLecheX86.Model.Layout.S_TPI_MARK,
    ConLecheX86.Model.Layout.S_TGEN_MARK, ConLecheX86.Model.Layout.S_FLUSH_N,
    ConLecheX86.Model.Layout.S_SMALL, ConLecheX86.Model.Layout.S_ARENA_END,
    ConLecheX86.Model.Layout.S_INST_MASK, ConLecheX86.Model.Layout.S_INST_BASE,
    ConLecheX86.Model.Layout.S_PN_N, ConLecheX86.Model.Layout.S_PN_NEXT,
    ZsRestJ, ConLecheX86.F2.Prove.Cap16.StepZero.ZsRest, ConLecheX86.F2.Prove.Cap16.StepZero.wrRest,
    ConLecheX86.F2.Prove.Cap16.StepZero.roRest, ConLecheX86.Prove.Cap16.ZeroSide.oWalkGen,
    ConLecheX86.Prove.Cap16.ZeroSide.oXrecTop, ConLecheX86.Prove.Cap16.ZeroSide.oXmapCount,
    ConLecheX86.Prove.Cap16.ZeroSide.oPnN, ConLecheX86.Prove.Cap16.ZeroSide.oPnNext,
    ConLecheX86.Prove.Cap16.ZeroSide.oFlushN, ConLecheX86.Prove.Cap16.ZeroSide.oXmapBase,
    ConLecheX86.Prove.Cap16.ZeroSide.oXrecBase, ConLecheX86.Prove.Cap16.ZeroSide.oPairBase,
    ConLecheX86.Prove.Cap16.ZeroSide.oRuletBase, ConLecheX86.Prove.Cap16.ZeroSide.oLeqvBase,
    ConLecheX86.Prove.Cap16.ZeroSide.oInstBase, ConLecheX86.Prove.Cap16.ZeroSide.oXmapMask,
    ConLecheX86.Prove.Cap16.ZeroSide.oXrecLimit, ConLecheX86.Prove.Cap16.ZeroSide.oPairMask,
    ConLecheX86.Prove.Cap16.ZeroSide.oRuletMask, ConLecheX86.Prove.Cap16.ZeroSide.oLeqvMask,
    ConLecheX86.Prove.Cap16.ZeroSide.oInstMask, ConLecheX86.Prove.Cap16.ZeroSide.oWalkBase,
    ConLecheX86.Prove.Cap16.ZeroSide.oArenaEnd,
    ConLecheX86.Prove.Cap16.ZeroSide.oLocalBase, ConLecheX86.Prove.Cap16.ZeroSide.oLocalMask,
    ConLecheX86.Prove.Cap16.ZeroSide.oLbvBase, ConLecheX86.Prove.Cap16.ZeroSide.Area.cells,
    ConLecheX86.Prove.Cap16.ZeroSide.ZsArgsJ.roWordsJ, ZsRestF2, ConLecheX86.Prove.Store.T1MCells, ConLecheX86.Prove.Store.T2MCells,
    ConLecheX86.Prove.Store.SideCells, ConLecheX86.F2.Flush.ZeroSide.ZsArgsF2.roWordsF2,
    ConLecheX86.F2.Flush.ZeroSide.ZsArgsF2.wrWordsF2, ConLecheX86.F2.Flush.ZeroSide.oT2mBase,
    ConLecheX86.F2.Flush.ZeroSide.oT2mMask, ConLecheX86.F2.Flush.ZeroSide.oT2mCount,
    ConLecheX86.F2.Flush.ZeroSide.oT1mBase, ConLecheX86.F2.Flush.ZeroSide.oT1mMask,
    ConLecheX86.F2.Flush.ZeroSide.oT1mCount, restOf, zsOf]
  ac_rfl

theorem vpOf_split (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) :
    (dataCM M F11 Front Lw L scan).VP S B w.s w.g ⊢
      (ConLecheX86.F2.Prove.Cap16.StepZero.ZsRestX2 (zsOf M F11 Front Lw L W S B d s' g' w) S ∗
        restOf M F11 Front Lw L
          (ConLecheX86.F2.Compose.PinSplitC16.rest F11 Front S B w.s w.g.o.1) S B d s' g' w) := by
  rw [vpOf_eq M F11 Front Lw L W scan S B d s' g' w]
  exact sepConj_mono_left (sepConj_mono_left (sepConj_mono_left ConLecheX86.F2.Prove.Kept.SecondX.X2HeldIs.any))

/-! ## The view at the state after the step -/

/-- **The cells of the view at a layout, less the opaque outer part and the two pure facts.** The nine groups
are `VW`'s own with `KnotWords` kept whole and the cap part's words written
as `capWords`; `Cells` adds DECL/BLOCK in front. -/
def afterViewOf (S B : BitVec 64) (d : DeclImg) (g : DG (theOuterCM F11 Front M Lw)) : SepProp :=
  ConLecheX86.Prove.F1.Decl.DeclCells S d ∗
    ((S + 1256#64) ↦₆₄ ConLecheX86.F2.Prove.F9.IfaceWhole.topW (theOuterCM F11 Front M Lw) S B g) ∗
    ConLecheX86.Prove.Store.StoreCells2 B S g.w.img ∗
    ConLecheX86.F2.Prove.View.wT.cells S g.w.tv ∗
    ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR S g.w.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗
    ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
    ConLecheX86.F2.Compose.OuterCap.capWords S g.o.2

/-- **The stage's cells, split**: the two pure facts the view carries as cells (`CapPureM` of the cap part and
`PureW` of the whole view), the opaque outer part at the state, and everything else (`afterViewOf`). An equality
of assertions: `Cells`, `VW`, `VRW`, `RestW` and `theOuterCM_cells` unfolded and the factors reordered. This is
the shape `v_after` has to reach. -/
theorem cellsCM_split (S B : BitVec 64) (d : DeclImg) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) :
    ConLecheX86.Prove.F9.Decl.Cells (ICM M F11 Front Lw L) S B d s g =
      (⌜ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw s g.o.2⌝ ∗
        ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B s g⌝ ∗
        (ConLecheX86.F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B s g.o.1 ∗
        afterViewOf M F11 Front Lw S B d g) := by
  show (ConLecheX86.Prove.F1.Decl.DeclCells S d ∗
    ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (theOuterCM F11 Front M Lw) M S B s g) = _
  simp only [ConLecheX86.F2.Prove.F9.IfaceWholeM.VW, ConLecheX86.F2.Prove.F9.IfaceWholeM.VRW,
    ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW, ConLecheX86.F2.Compose.OuterCap.theOuterCM_cells, afterViewOf]
  ac_rfl

omit [XHost] in
/-- The second tenant's cells at zero words are LX's cells there: zero words tie to any base. -/
theorem frLx_cells_zeros (S : BitVec 64) (n : Nat) (b : BitVec 64) :
    ConLecheX86.Hand.Kept.FrLx.cells S ⟨List.replicate n 0#64, b⟩ =
      ConLecheX86.Hand.Lx.LxCells S (ConLecheX86.Hand.Kept.FrLx.lxBase S) (List.replicate n 0#64) := by
  rw [ConLecheX86.Hand.Kept.FrLx.cells_def]
  exact pure_sepConj_of_true (Or.inl (by simp only [List.length_replicate])) _

/-- A 64-bit word read back from its natural number. -/
theorem ofNat_toNat (v : BitVec 64) : BitVec.ofNat 64 v.toNat = v :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt])

/-- A 64-bit word of at least three, less three, read back from its natural number less three. -/
theorem ofNat_toNat_sub3 (v : BitVec 64) (h : 3 ≤ v.toNat) : BitVec.ofNat 64 (v.toNat - 3) = v - 3#64 := by
  apply BitVec.eq_of_toNat_eq
  have hlt : v.toNat < 18446744073709551616 := v.isLt
  rw [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [Nat.reducePow, Nat.reduceMod]
  lia

/-- **`S_ARENA_LIMIT_APP`'s value after the zero step**: the arena's end word less three, as `StoreCells2` holds
it (the limit less three, in units) and as the text writes it, at a cap ghost tied to a map whose arena has at
least three units. -/
theorem arenaEnd_app {σ : St L2} {g : ConLecheX86.Compose.OuterCap.CapG}
    (hc : ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw σ g) (h3 : 3 ≤ M.arenaWords)
    (hw : M.arenaWords ≤ ConLecheX86.F2.Model.Layout.C_ARENA_WORDS) :
    BitVec.ofNat 64 (g.arenaEnd.toNat - 3) = g.arenaEnd - 3#64 := by
  have ht := ConLecheX86.F2.Compose.OuterCap.CapTie.arenaEnd_toNat hc.2 hw
  exact ofNat_toNat_sub3 _ (by lia)

omit [XHost] in
theorem x2Held_awake (S b : BitVec 64) (m : ConLecheX86.Model.FormSets.Sets) :
    ConLecheX86.F2.Prove.Kept.SecondX.X2Held S b m = ConLecheX86.F2.Prove.Kept.SecondX.X2HeldIs S b false m := rfl

/-- **The frame of the unsplit step**: every cell of `v_after`'s two sides except the two pin words, the opaque
rest they go back into, and the pure cells. It is named once because the entailment that turns
`(S_PN_N ↦ 0) ∗ (S_PN_NEXT ↦ 0) ∗ rest` into the capped outer part has to be framed by something, and Lean
cannot infer the frame of a `sepConj_mono_left` from the two sides. The two mask words `S_PAIR_MASK` (592) and
`S_LOCAL_MASK` (656) are in it, which is why they come out on the right of `vAfterOf` as they do in
`vpOf_split`. -/
def afterFrame (S B : BitVec 64) (d : DeclImg) (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32)
    (aw : List (BitVec 64)) (lim lr : BitVec 64) (pl : Nat) : SepProp :=
  X86WP.Heap.pointsToWords32 B (w.img2.us ++ w.sus) ∗
    ConLecheX86.Prove.Store.HotCellsApp2 S w.img2.tapp ∗
    ConLecheX86.Prove.Store.HotCellsLam2 S w.img2.tlam ∗
    ConLecheX86.Prove.Store.HotCellsPi2 S w.img2.tpi ∗
    ((S + 72#64) ↦₆₄ BitVec.ofNat 64 (W.scr S B w.s w.g).toNat) ∗ ((S + 80#64) ↦₆₄ w.g.o.2.arenaEnd) ∗
    ((S + 88#64) ↦₆₄ (w.g.o.2.arenaEnd - 3#64)) ∗
    (w.g.w.kept.x.mbase ↦₆₄* List.replicate w.g.w.kept.x.slots.length 0#64) ∗
    (w.g.w.kept.x.rbase ↦₆₄* List.replicate w.g.w.kept.x.recs.length 0#64) ∗
    (w.g.w.kept.p.base ↦₆₄* List.replicate w.g.w.kept.p.ws.length 0#64) ∗
    (w.g.w.kept.rule.base ↦₆₄* List.replicate w.g.w.kept.rule.ws.length 0#64) ∗
    ((S + 56098816#64) ↦₆₄* List.replicate ConLecheX86.F2.Prove.Kept.SecondX.spareLen 0#64) ∗ ((S + 56098816#64) ↦₆₄* w.g.w.kept.leqv.spare) ∗
    (w.g.w.kept.leqv.base ↦₆₄* List.replicate w.g.w.kept.leqv.ws.length 0#64) ∗
    (w.g.w.kept.l.base ↦₆₄* List.replicate w.g.w.kept.l.ws.length 0#64) ∗
    (w.g.w.kept.lbvB ↦₆₄* List.replicate w.g.w.kept.lbv.length 0#64) ∗
    (w.g.w.kept.t1m.base ↦₆₄* List.replicate w.g.w.kept.t1m.slots.length 0#64) ∗
    (w.g.w.kept.t2m.base ↦₆₄* List.replicate w.g.w.kept.t2m.slots.length 0#64) ∗
    ((S + 1536#64) ↦₆₄ w.g.w.kept.t1m.base) ∗
    ((S + 1544#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ w.g.w.kept.t1m.lg - 1) * 8)) ∗
    ((S + 1552#64) ↦₆₄ BitVec.ofNat 64 (61 - w.g.w.kept.t1m.lg)) ∗ ((S + 1560#64) ↦₆₄ 0#64) ∗
    ((S + 1568#64) ↦₆₄ BitVec.ofNat 64 w.g.w.kept.t1m.limit) ∗
    X86WP.Heap.pointsToWords32 w.g.w.kept.t1m.bbase w.g.w.kept.t1m.bits ∗
    ((S + 1496#64) ↦₆₄ w.g.w.kept.t2m.base) ∗
    ((S + 1504#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ w.g.w.kept.t2m.lg - 1) * 8)) ∗
    ((S + 1512#64) ↦₆₄ BitVec.ofNat 64 (61 - w.g.w.kept.t2m.lg)) ∗ ((S + 1520#64) ↦₆₄ 0#64) ∗
    ((S + 1528#64) ↦₆₄ BitVec.ofNat 64 w.g.w.kept.t2m.limit) ∗
    (w.g.w.kept.mem.base ↦₆₄* List.replicate w.g.w.kept.mem.ws.length 0#64) ∗
    (w.g.w.kept.mem.base2 ↦₆₄* List.replicate w.g.w.kept.mem.ws2.length 0#64) ∗
    ((S + 2490368#64) ↦₆₄* List.replicate (w.g.w.kept.mem.ws3 ++ ConLecheX86.F2.Prove.Ctx.pairs w.g.w.kept.mem.fr.ctx.fv).length 0#64) ∗
    ConLecheX86.F2.Prove.Kept.MemoTable.tagCells S w.g.w.kept.mem ∗
    ((S + 281018368#64) ↦₆₄* List.replicate w.g.w.kept.mem.fr.lpu.ws.length 0#64) ∗
    ((S + 276824320#64) ↦₆₄ 0#64) ∗ ConLecheX86.Hand.Kept.FrLpu.dictCells S w.g.w.kept.mem.fr.lpu ∗
    ((S + 297795584#64) ↦₆₄* List.replicate w.g.w.kept.mem.fr.lpu.ws2.length 0#64) ∗
    ((S + 276824832#64) ↦₆₄ 0#64) ∗ ConLecheX86.Hand.Kept.FrLpu.dict2Cells S w.g.w.kept.mem.fr.lpu ∗
    ((S + 3632#64) ↦₆₄ ConLecheX86.Hand.Kept.FrLx.lxBase S) ∗
    (ConLecheX86.Hand.Kept.FrLx.lxBase S ↦₆₄* List.replicate w.g.w.kept.mem.fr.lx.lxws.length 0#64) ∗
    ((S + 37748736#64) ↦₆₄* List.replicate w.g.w.kept.mem.fr.wsc.ws.length 0#64) ∗
    ((S + 520093696#64) ↦₆₄* List.replicate w.g.w.kept.mem.fr.llq.ws.length 0#64) ∗
    ((S + 1576#64) ↦₆₄ w.g.w.kept.mem.fr.pwm.base) ∗ ((S + 1584#64) ↦₆₄ 0#64) ∗
    (w.g.w.kept.mem.fr.pwm.base ↦₆₄* List.replicate w.g.w.kept.mem.fr.pwm.slots.length 0#64) ∗
    ((S + 2850816#64) ↦₆₄* List.replicate w.g.w.kept.mem.fr.xs.mask.length 0#64) ∗
    ConLecheX86.F2.Prove.Walk.Wn.NumCells S w.g.w.kept.mem.num.1 ∗
    ConLecheX86.Hand.Kept.WkTab.doorCells S ∗
    ConLecheX86.Hand.Kept.FrXs.cntCells S w.g.w.kept.mem.fr.xs ∗ ConLecheX86.Hand.Kept.HmW.cells S w.g.w.kept.mem.fr.xs.w ∗ ConLecheX86.Hand.Kept.FrXs.stkCells S w.g.w.kept.mem.fr.xs ∗
    ((S + 3672#64) ↦₆₄ 0#64) ∗ ConLecheX86.Hand.Kept.FrCtx.tabCells S w.g.w.kept.mem.fr.ctx ∗
    ((S + 3688#64) ↦₆₄ w.g.w.kept.mem.fr.ask.base) ∗
    (w.g.w.kept.mem.fr.ask.base ↦₆₄* List.replicate w.g.w.kept.mem.fr.ask.ws.length 0#64) ∗
    ConLecheX86.Hand.Kept.FrHome.cells S w.g.w.kept.mem.fr.home ∗
    ((S + 58265664#64) ↦₆₄ 0#64) ∗ ((S + 58265672#64) ↦₆₄ 0#64) ∗ ((S + 58265680#64) ↦₆₄ w.g.w.kept.mem.fr.later.cnt) ∗ X86WP.Heap.pointsToWords32 (S + 58720320#64) w.g.w.kept.mem.fr.later.ws ∗ ((S + 3888#64) ↦₃₂ w.g.w.kept.mem.fr.len) ∗
    ((S + 56623104#64) ↦₆₄* List.replicate (w.g.w.kept.mem.fr.ask.rk ++ w.g.w.kept.mem.fr.ask.hot).length 0#64) ∗
    (w.g.w.kept.wb ↦₆₄* aw) ∗ ((S + 532#64) ↦₃₂ gw) ∗
    ((S + 552#64) ↦₆₄ 1#64) ∗ ((S + 576#64) ↦₆₄ 0#64) ∗
    ((S + 560#64) ↦₆₄ BitVec.ofNat 64 ((w.g.w.kept.x.n - 1) * 8)) ∗
    ((S + 568#64) ↦₆₄ w.g.w.kept.x.mark) ∗
    ((S + 584#64) ↦₆₄ BitVec.ofNat 64 w.g.w.kept.x.limit) ∗
    ConLecheX86.F2.Prove.Kept.SecondX.X2HeldIs S w.g.w.kept.x.base2 false ∅ ∗
    ((S + 880#64) ↦₆₄ w.g.w.kept.x.mbase) ∗ ((S + 888#64) ↦₆₄ w.g.w.kept.x.rbase) ∗
    ((S + 2152#64) ↦₆₄ BitVec.ofNat 64 w.g.w.kept.x.rlim) ∗
    ((S + 592#64) ↦₆₄ BitVec.ofNat 64 ((w.g.w.kept.p.n - 1) * 32)) ∗
    ((S + 600#64) ↦₆₄ BitVec.ofNat 64 (59 - w.g.w.kept.p.lg)) ∗ ((S + 896#64) ↦₆₄ w.g.w.kept.p.base) ∗
    ((S + 656#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ w.g.w.kept.l.lg - 1) * 32)) ∗
    ((S + 664#64) ↦₆₄ BitVec.ofNat 64 (59 - w.g.w.kept.l.lg)) ∗ ((S + 1480#64) ↦₆₄ w.g.w.kept.l.base) ∗
    ((S + 528#64) ↦₃₂ BitVec.ofNat 32 w.g.w.kept.l.gen) ∗
    ((S + 608#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ w.g.w.kept.rule.lg - 1) * 16)) ∗
    ((S + 616#64) ↦₆₄ BitVec.ofNat 64 (60 - w.g.w.kept.rule.lg)) ∗ ((S + 904#64) ↦₆₄ w.g.w.kept.rule.base) ∗
    ((S + 624#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ w.g.w.kept.leqv.lg - 1) * 16)) ∗
    ((S + 632#64) ↦₆₄ BitVec.ofNat 64 (60 - w.g.w.kept.leqv.lg)) ∗ ((S + 912#64) ↦₆₄ w.g.w.kept.leqv.base) ∗
    ((S + 928#64) ↦₆₄ w.g.w.kept.wb) ∗ ((S + 1488#64) ↦₆₄ w.g.w.kept.lbvB) ∗
    ConLecheX86.Prove.Store.LitCell S lr ∗
    ((S + 448#64) ↦₆₄ w.g.w.kept.irTop) ∗ ((S + 456#64) ↦₆₄ w.g.w.kept.irK) ∗ ((S + 464#64) ↦₃₂ w.g.w.kept.irOne) ∗
    ((S + 472#64) ↦₆₄ w.g.w.kept.ilTop) ∗ ((S + 480#64) ↦₆₄ w.g.w.kept.ilK) ∗
    ((S + 3840#64) ↦₆₄ w.g.w.kept.irK48) ∗
    ((S + 3584#64) ↦₆₄ w.g.w.kept.mem.slot) ∗ ((S + 3592#64) ↦₆₄ w.g.w.kept.mem.mask) ∗
    ((S + 3600#64) ↦₆₄ w.g.w.kept.mem.mask2) ∗ ((S + 3608#64) ↦₆₄ w.g.w.kept.mem.base2) ∗
    ((S + 640#64) ↦₆₄ w.g.w.kept.mem.zmask) ∗ ((S + 920#64) ↦₆₄ w.g.w.kept.mem.base) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) w.g.w.kept.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S w.g.w.kept.bt w.g.w.kept.bf ∗
    ConLecheX86.F2.Prove.Cap16.Part119.PV.cells S w.vi2 ∗ ConLecheX86.Prove.Env.EnvCells S w.e2 ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) w.g.w.hs ∗
    ConLecheX86.Prove.F7.LimitCell S lim ∗ ConLecheX86.Prove.F7.FuelCell S w.g.phi ∗
    ConLecheX86.Prove.F7.TowerCell S false ∗
    ((S + 2048#64) ↦₆₄ BitVec.ofNat 64 (W.scr S B w.s w.g).toNat) ∗ ((S + 2056#64) ↦₆₄ w.g.o.2.scrMark) ∗
    ((S + 2064#64) ↦₆₄ w.g.o.2.tappMark) ∗ ((S + 2072#64) ↦₆₄ w.g.o.2.tlamMark) ∗ ((S + 2080#64) ↦₆₄ w.g.o.2.tpiMark) ∗
    ((S + 2088#64) ↦₆₄ w.g.o.2.tgenMark) ∗ ((S + 2096#64) ↦₆₄ (w.g.o.2.flushN + 1#64)) ∗
    ((S + 2104#64) ↦₆₄ BitVec.ofNat 64 w.st2.top) ∗ ((S + 2112#64) ↦₆₄ BitVec.ofNat 64 pl) ∗
    ((S + 2184#64) ↦₆₄ w.g.o.2.small) ∗ ((S + 2192#64) ↦₆₄ w.g.o.2.arenaEnd) ∗
    ((S + 1272#64) ↦₆₄ (w.e2.eb + BitVec.ofNat 64 (8 * w.e2.et))) ∗
    ConLecheX86.Prove.F1.Decl.DeclCells S d

set_option maxRecDepth 1000000 in
theorem vAfterOf (RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W)
    (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64))
    (hg : g' = ConLecheX86.F2.Prove.Cap16.PartStep.afterG w.g
      (ConLecheX86.F2.Prove.Cap16.DataCM.wOfCM M F11 Front Lw S B w.s w.g w.img2 w.vi2 w.e2 w.st2) w.st2.top)
    (hscr : W.scr S B w.s w.g = g'.o.2.scrBase)
    (hF : F11.cells S B w.s w.g.o.1.2.1 ⊢
      F11.cells S B (szOf M F11 Front Lw L S B d s' g' w) w.g.o.1.2.1)
    (hP : Front.cells S B w.s w.g.o.1.2.2 ⊢
      Front.cells S B (szOf M F11 Front Lw L S B d s' g' w) w.g.o.1.2.2)
    (hI : ConLecheX86.Link.InlineOK (szOf M F11 Front Lw L S B d s' g' w).rs.store
      (szOf M F11 Front Lw L S B d s' g' w).inl.1 (szOf M F11 Front Lw L S B d s' g' w).inl.2)
    (hpst : (szOf M F11 Front Lw L S B d s' g' w).pst = { w.s.pst with parsed := #[], next := 0 })
    (hpins : (szOf M F11 Front Lw L S B d s' g' w).pins = w.s.pins)
    (hcapM : ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw (szOf M F11 Front Lw L S B d s' g' w)
      (gzOf M F11 Front Lw L S B d s' g' w gw aw).o.2)
    (hpureW : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B
      (szOf M F11 Front Lw L S B d s' g' w) (gzOf M F11 Front Lw L S B d s' g' w gw aw))
    (hgeo : ConLecheX86.F2.Prove.Kept.MemoTable.TblGeom w.g.w.kept.mem) (hspare : w.g.w.kept.rule.spare.length = ConLecheX86.F2.Prove.Kept.SecondX.spareLen)
    (h3 : 3 ≤ M.arenaWords) (hw : M.arenaWords ≤ ConLecheX86.F2.Model.Layout.C_ARENA_WORDS) :
    ConLecheX86.F2.Prove.Cap16.StepZero.AfterCellsX2 S B d
        (ghost W RV (dataCM M F11 Front Lw L scan) S B w.s w.g w.img' w.gg w.lo)
        w.img2 w.vi2 w.e2 w.st2 w.sus (zsOf M F11 Front Lw L W S B d s' g' w) gw aw
        (restOf M F11 Front Lw L
          (ConLecheX86.F2.Compose.PinSplitC16.rest F11 Front S B w.s w.g.o.1) S B d s' g' w) ⊢
      ConLecheX86.Prove.F9.Decl.Cells (ICM M F11 Front Lw L) S B d
          (szOf M F11 Front Lw L S B d s' g' w) (gzOf M F11 Front Lw L S B d s' g' w gw aw) := by
  refine Entails.trans (Entails.of_eq (by
      simp only [hg, afterViewOf, gzOf, szOf, zeroKeptOf, afterFrame,
      ConLecheX86.F2.Prove.Cap16.StepZero.AfterCellsX2, ConLecheX86.Hand.Flush.ZeroSideX2.X2Clear, x2Held_awake, ConLecheX86.F2.Prove.Cap16.StepZero.AfterCellsPW, ConLecheX86.Hand.Flush.ZeroSidePW.ZsArgsPW.pwm,
      ConLecheX86.Hand.Flush.ZeroSidePW.oPwmBase, ConLecheX86.Hand.Flush.ZeroSidePW.oPwmCount, frPwm_cells_zero,
      ConLecheX86.Hand.Flush.ZeroSidePW.ZsArgsPW.tbl3, ConLecheX86.Hand.Flush.ZeroSidePW.ZsArgsPW.mask, ConLecheX86.Hand.Flush.ZeroSidePW.oLongv, ConLecheX86.Hand.Flush.ZeroSidePW.oFmask, ConLecheX86.Hand.Flush.ZeroSidePW.oCtxTop, ConLecheX86.Hand.Flush.ZeroSidePW.oAskBase, ConLecheX86.Hand.Flush.ZeroSidePW.oRk, ConLecheX86.Hand.Flush.ZeroSidePW.oNq, ConLecheX86.Hand.Flush.ZeroSidePW.oNqA, ConLecheX86.Hand.Kept.FrLater.cells, ConLecheX86.Hand.Kept.FrLater.zero, ConLecheX86.Hand.Flush.ZeroSidePW.ZsArgsPW.ask,
      ConLecheX86.F2.Prove.Cap16.StepZero.AfterCellsLX8, ConLecheX86.Hand.Flush.ZeroSideLX8.oArenaLimitApp, ConLecheX86.Hand.Flush.ZeroSideLX8.ZsArgsLX8.wsc,
      ConLecheX86.Hand.Flush.ZeroSideLX8.ZsArgsLX8.lpu2, ConLecheX86.Hand.Flush.ZeroSideLX8.oLpu2Tbl,
      ConLecheX86.Hand.Flush.ZeroSideLX8.oLpud2N,
      ConLecheX86.Hand.Flush.ZeroSideLX8.ZsArgsLX8.llq, ConLecheX86.Hand.Flush.ZeroSideE8.oWsc,
      ConLecheX86.Hand.Flush.ZeroSideE8.oLlq, frWsc_cells_at, frLlq_cells_at,
      ConLecheX86.Hand.Kept.FrWsc.zero, ConLecheX86.Hand.Kept.FrLlq.zero,
      ConLecheX86.F2.Prove.Cap16.StepZero.AfterCellsLX, ConLecheX86.Hand.Flush.ZeroSideLX.ZsArgsLX.lx,
      ConLecheX86.Hand.Flush.ZeroSideLX.oLxBase, ConLecheX86.Hand.Lx.oLxBase, ConLecheX86.Hand.Lx.LxCells,
      ConLecheX86.Hand.Kept.FrLx.zero, ConLecheX86.Hand.Kept.FrLx.lxBase,
      ConLecheX86.F2.Prove.Cap16.StepZero.AfterCellsE7, ConLecheX86.F2.Prove.Cap16.StepZero.AfterCellsF2,
      ConLecheX86.Hand.Flush.ZeroSideE7.ZsArgsE7.lpu, ConLecheX86.Hand.Flush.ZeroSideE7.oLpuTbl,
      ConLecheX86.Hand.Flush.ZeroSideE7.oLpudN,
      ConLecheX86.F2.Prove.Cap16.StepZero.AfterCellsJ, ConLecheX86.F2.Prove.Cap16.StepZero.AfterCells,
      ConLecheX86.F2.Flush.ZeroSide.ZsArgsF2.wrWordsF2', ConLecheX86.Prove.Store.SideImg.n,
      ConLecheX86.Prove.Store.T1MCells, ConLecheX86.Prove.Store.T2MCells,
    ConLecheX86.Prove.Store.SideCells, ConLecheX86.F2.Flush.ZeroSide.ZsArgsF2.roWordsF2,
    ConLecheX86.F2.Flush.ZeroSide.ZsArgsF2.wrWordsF2, ConLecheX86.F2.Flush.ZeroSide.oT2mBase,
    ConLecheX86.F2.Flush.ZeroSide.oT2mMask, ConLecheX86.F2.Flush.ZeroSide.oT2mCount,
    ConLecheX86.F2.Flush.ZeroSide.oT1mBase, ConLecheX86.F2.Flush.ZeroSide.oT1mMask,
    ConLecheX86.F2.Flush.ZeroSide.oT1mCount,
      ConLecheX86.Prove.Cap16.ZeroSide.ZsArgs.wrWords', ConLecheX86.Prove.Cap16.ZeroSide.ZsArgs.roWords,
      ConLecheX86.Prove.Cap16.ZeroSide.ZsArgsJ.roWordsJ, ConLecheX86.Prove.Cap16.ZeroSide.Area.zeroed,
      ConLecheX86.Prove.Cap16.ZeroSide.Area.cells, restOf, zsOf, ghost,
      ConLecheX86.F2.Prove.Cap16.DataCM.dataCM, ConLecheX86.F2.Prove.Cap16.PartStep.afterG,
      ConLecheX86.F2.Prove.Cap16.DataCM.wOfCM, ConLecheX86.Prove.Env.EnvCells,
      ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR, ConLecheX86.F2.Prove.F9.IfaceWhole.topW,
      ConLecheX86.Prove.Cap16.ScanCell, ConLecheX86.Prove.Cap16.PromoTopCell,
      ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.Cap16.O_PROMO_LIMIT,
      ConLecheX86.Prove.Cap16.O_ENV_SCAN, ConLecheX86.Prove.Cap16.ZeroSide.oWalkGen,
      ConLecheX86.Prove.Cap16.ZeroSide.oXrecTop, ConLecheX86.Prove.Cap16.ZeroSide.oXmapCount,
      ConLecheX86.Prove.Cap16.ZeroSide.oPnN, ConLecheX86.Prove.Cap16.ZeroSide.oPnNext,
      ConLecheX86.Prove.Cap16.ZeroSide.oArenaTop, ConLecheX86.Prove.Cap16.ZeroSide.oArenaLimit,
      ConLecheX86.Prove.Cap16.ZeroSide.oFlushN, ConLecheX86.Prove.Cap16.ZeroSide.oXmapMask,
      ConLecheX86.Prove.Cap16.ZeroSide.oXrecLimit, ConLecheX86.Prove.Cap16.ZeroSide.oXmapBase,
      ConLecheX86.Prove.Cap16.ZeroSide.oXrecBase, ConLecheX86.Prove.Cap16.ZeroSide.oPairBase,
      ConLecheX86.Prove.Cap16.ZeroSide.oPairMask, ConLecheX86.Prove.Cap16.ZeroSide.oRuletBase,
      ConLecheX86.Prove.Cap16.ZeroSide.oRuletMask, ConLecheX86.Prove.Cap16.ZeroSide.oLeqvBase,
      ConLecheX86.Prove.Cap16.ZeroSide.oLeqvMask, ConLecheX86.Prove.Cap16.ZeroSide.oInstBase,
      ConLecheX86.Prove.Cap16.ZeroSide.oInstMask, ConLecheX86.Prove.Cap16.ZeroSide.oWalkBase,
      ConLecheX86.Prove.Cap16.ZeroSide.oScrBase, ConLecheX86.Prove.Cap16.ZeroSide.oArenaEnd,
      ConLecheX86.Prove.Cap16.ZeroSide.oLocalBase, ConLecheX86.Prove.Cap16.ZeroSide.oLocalMask,
      ConLecheX86.Prove.Cap16.ZeroSide.oLbvBase, ConLecheX86.F2.Prove.View.KeptW.lbvI,
      ConLecheX86.Prove.F5.Read.LbvImg.cells, ConLecheX86.Prove.F5.Read.sLbvBase,
      ConLecheX86.Prove.Kept.XCells, ConLecheX86.Prove.Kept.PairCells, ConLecheX86.Prove.Kept.LGCells,
      ConLecheX86.Prove.Kept.LCells, ConLecheX86.Prove.Kept.DCells, ConLecheX86.Prove.View.oRuleB,
      ConLecheX86.Prove.View.oRuleM, ConLecheX86.Prove.View.oRuleS, ConLecheX86.Prove.View.oLeqvB,
      ConLecheX86.Prove.View.oLeqvM, ConLecheX86.Prove.View.oLeqvS,
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.Prove.Store.StoreCells2,
      ConLecheX86.Model.Layout.S_SCR_BASE, ConLecheX86.Model.Layout.S_SCR_MARK,
      ConLecheX86.Model.Layout.S_TAPP_MARK, ConLecheX86.Model.Layout.S_TLAM_MARK,
      ConLecheX86.Model.Layout.S_TPI_MARK, ConLecheX86.Model.Layout.S_TGEN_MARK,
      ConLecheX86.Model.Layout.S_FLUSH_N, ConLecheX86.Model.Layout.S_PROMO_TOP,
      ConLecheX86.Model.Layout.S_PROMO_LIMIT, ConLecheX86.Model.Layout.S_SMALL,
      ConLecheX86.Model.Layout.S_ARENA_END, ConLecheX86.Model.Layout.S_ENV_SCAN,
      ConLecheX86.Model.Layout.S_INST_MASK, ConLecheX86.Model.Layout.S_INST_BASE,
      ConLecheX86.F2.Prove.Cap16.ZeroJoin.afterImg_ws, ConLecheX86.F2.Prove.Cap16.ZeroJoin.afterImg_top,
      ConLecheX86.F2.Prove.Cap16.ZeroJoin.afterImg_limit, ConLecheX86.F2.Prove.Cap16.ZeroJoin.afterImg_tapp,
      ConLecheX86.F2.Prove.Cap16.ZeroJoin.afterImg_tlam, ConLecheX86.F2.Prove.Cap16.ZeroJoin.afterImg_tpi,
      List.length_replicate, hscr, ofNat_toNat,
      ConLecheX86.Prove.Kept.XImg.n, ConLecheX86.Prove.Kept.PairImg.n,
      ← ConLecheX86.Hand.KeptTblArea.tblArea_join_zero hgeo, ConLecheX86.F2.Compose.OuterCap.capWords,
      ConLecheX86.F2.Prove.View.irTailW, ConLecheX86.F2.Prove.Kept.MemoTable.tblAll,
      ConLecheX86.F2.Prove.Kept.MemoTable.tblCells, ConLecheX86.F2.Prove.Kept.MemoTable.tbl1Cells,
      ConLecheX86.F2.Prove.Kept.MemoTable.tbl2Cells, ConLecheX86.F2.Prove.Kept.MemoTable.tbl3Cells, tag_zero, ConLecheX86.Hand.KeptTblArea.zeroImg_base, ConLecheX86.Hand.KeptTblArea.zeroImg_slot,
    ConLecheX86.Hand.KeptTblArea.zeroImg_mask, ConLecheX86.Hand.KeptTblArea.zeroImg_zmask,
    ConLecheX86.Hand.KeptTblArea.zeroImg_mask2, ConLecheX86.Hand.KeptTblArea.zeroImg_base2,
    ConLecheX86.Hand.KeptTblArea.zeroImg_ws, ConLecheX86.Hand.KeptTblArea.zeroImg_ws2, ws3_zero,
    ConLecheX86.F2.Prove.Kept.MemoTable.tblRest, ConLecheX86.F2.Prove.Kept.MemoTable.frCells, ConLecheX86.Hand.KeptTblArea.zeroImg_fr,
    ConLecheX86.F2.Prove.Kept.MemoTable.frZero, frXs_cells_at, frCtx_cells_zero, num_zero, ConLecheX86.Hand.Kept.FrXs.zero, ConLecheX86.Hand.Kept.FrLpu.zero,
    ConLecheX86.Hand.Kept.FrLpu.cells, frLx_cells_zeros, ConLecheX86.Hand.Kept.FrLpu.dictCells,
    ConLecheX86.Hand.Kept.FrLpu.cells1, ConLecheX86.Hand.Kept.FrLpu.cells2,
    ConLecheX86.Hand.Kept.FrLpu.dict2Cells, ← cnt2_at, ← ConLecheX86.Hand.Kept.FrLpu.tbl2_addr,
    ← ConLecheX86.Hand.Kept.FrLpu.cnt_addr, ← ConLecheX86.Hand.Kept.FrLpu.tbl_addr, sepConj_emp]
      ac_rfl :
    _ = (⌜ConLecheX86.F2.Prove.Cap16.StepZero.WalkCond (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgs gw aw⌝ ∗
      ⌜ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw w.s w.g.o.2⌝ ∗
      ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B w.s w.g⌝ ∗
      ⌜ConLecheX86.Hand.Kept.FrLx.Tie S w.g.w.kept.mem.fr.lx⌝ ∗
      ((((S + 848#64) ↦₆₄ 0#64) ∗ ((S + 856#64) ↦₆₄ 0#64) ∗
        ConLecheX86.F2.Compose.PinSplitC16.rest F11 Front S B w.s w.g.o.1) ∗ afterFrame M F11 Front Lw L W S B d w gw aw w.g.lim w.g.w.kept.lr w.g.o.2.promoLimit.toNat)))) ?_
  refine Entails.pure_left fun _hwalk => Entails.pure_left fun _hc0 => Entails.pure_left fun _hp0 =>
    Entails.pure_left fun _htie => ?_
  have h88 := arenaEnd_app M Lw _hc0 h3 hw
  have hrk : w.g.w.kept.mem.fr.ask.rk.length = 131072 := _hp0.1.2.2.2.2.2.mem.2.2.2.2.2.2.2.2.1.rkTab.len.trans ConLecheX86.Hand.Kept.FrRk.RK_WORDS_eq
  have hl3 : w.g.w.kept.mem.ws3.length = ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS :=
    (ConLecheX86.F2.Prove.Kept.MemoTable.TblOK.long _hp0.1.2.2.2.2.2.mem.1.1).1
  have hlz := longFront_zero S (hl3.trans ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS_eq) (_hp0.1.2.2.2.2.2.mem.2.2.2.2.2.2.2.1.2.2.2.len : w.g.w.kept.mem.fr.ctx.fv.length = 1024)
  refine Entails.trans (SepProp.sepConj_mono_left
      (ConLecheX86.F2.Compose.PinSplitC16.unsplit F11 Front hpst hpins hI hF hP)) ?_
  rw [cellsCM_split, show (gzOf M F11 Front Lw L S B d s' g' w gw aw).o.1 = w.g.o.1 from by subst hg; rfl]
  refine Entails.trans ?_ (Entails.of_eq (by ac_rfl :
    (⌜ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw (szOf M F11 Front Lw L S B d s' g' w) (gzOf M F11 Front Lw L S B d s' g' w gw aw).o.2⌝ ∗
      ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B (szOf M F11 Front Lw L S B d s' g' w) (gzOf M F11 Front Lw L S B d s' g' w gw aw)⌝ ∗
      ((ConLecheX86.F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B (szOf M F11 Front Lw L S B d s' g' w) w.g.o.1 ∗ afterViewOf M F11 Front Lw S B d (gzOf M F11 Front Lw L S B d s' g' w gw aw))) = _))
  refine Entails.pure_right hcapM (Entails.pure_right hpureW (Entails.of_eq (by
    simp only [hg, afterViewOf, gzOf, szOf, zeroKeptOf, afterFrame,
      ConLecheX86.F2.Prove.Cap16.StepZero.AfterCellsX2, ConLecheX86.Hand.Flush.ZeroSideX2.X2Clear, x2Held_awake, ConLecheX86.F2.Prove.Cap16.StepZero.AfterCellsPW, ConLecheX86.Hand.Flush.ZeroSidePW.ZsArgsPW.pwm,
      ConLecheX86.Hand.Flush.ZeroSidePW.oPwmBase, ConLecheX86.Hand.Flush.ZeroSidePW.oPwmCount, frPwm_cells_zero,
      ConLecheX86.Hand.Flush.ZeroSidePW.ZsArgsPW.tbl3, ConLecheX86.Hand.Flush.ZeroSidePW.ZsArgsPW.mask, ConLecheX86.Hand.Flush.ZeroSidePW.oLongv, ConLecheX86.Hand.Flush.ZeroSidePW.oFmask, ConLecheX86.Hand.Flush.ZeroSidePW.oCtxTop, ConLecheX86.Hand.Flush.ZeroSidePW.oAskBase, ConLecheX86.Hand.Flush.ZeroSidePW.oRk, ConLecheX86.Hand.Flush.ZeroSidePW.oNq, ConLecheX86.Hand.Flush.ZeroSidePW.oNqA, ConLecheX86.Hand.Kept.FrLater.cells, ConLecheX86.Hand.Kept.FrLater.zero, ConLecheX86.Hand.Flush.ZeroSidePW.ZsArgsPW.ask,
      ConLecheX86.F2.Prove.Cap16.StepZero.AfterCellsLX8, ConLecheX86.Hand.Flush.ZeroSideLX8.oArenaLimitApp, ConLecheX86.Hand.Flush.ZeroSideLX8.ZsArgsLX8.wsc,
      ConLecheX86.Hand.Flush.ZeroSideLX8.ZsArgsLX8.lpu2, ConLecheX86.Hand.Flush.ZeroSideLX8.oLpu2Tbl,
      ConLecheX86.Hand.Flush.ZeroSideLX8.oLpud2N,
      ConLecheX86.Hand.Flush.ZeroSideLX8.ZsArgsLX8.llq, ConLecheX86.Hand.Flush.ZeroSideE8.oWsc,
      ConLecheX86.Hand.Flush.ZeroSideE8.oLlq, frWsc_cells_at, frLlq_cells_at,
      ConLecheX86.Hand.Kept.FrWsc.zero, ConLecheX86.Hand.Kept.FrLlq.zero,
      ConLecheX86.F2.Prove.Cap16.StepZero.AfterCellsLX, ConLecheX86.Hand.Flush.ZeroSideLX.ZsArgsLX.lx,
      ConLecheX86.Hand.Flush.ZeroSideLX.oLxBase, ConLecheX86.Hand.Lx.oLxBase, ConLecheX86.Hand.Lx.LxCells,
      ConLecheX86.Hand.Kept.FrLx.zero, ConLecheX86.Hand.Kept.FrLx.lxBase,
      ConLecheX86.F2.Prove.Cap16.StepZero.AfterCellsE7, ConLecheX86.F2.Prove.Cap16.StepZero.AfterCellsF2,
      ConLecheX86.Hand.Flush.ZeroSideE7.ZsArgsE7.lpu, ConLecheX86.Hand.Flush.ZeroSideE7.oLpuTbl,
      ConLecheX86.Hand.Flush.ZeroSideE7.oLpudN,
      ConLecheX86.F2.Prove.Cap16.StepZero.AfterCellsJ, ConLecheX86.F2.Prove.Cap16.StepZero.AfterCells,
      ConLecheX86.F2.Flush.ZeroSide.ZsArgsF2.wrWordsF2', ConLecheX86.Prove.Store.SideImg.n,
      ConLecheX86.Prove.Store.T1MCells, ConLecheX86.Prove.Store.T2MCells,
    ConLecheX86.Prove.Store.SideCells, ConLecheX86.F2.Flush.ZeroSide.ZsArgsF2.roWordsF2,
    ConLecheX86.F2.Flush.ZeroSide.ZsArgsF2.wrWordsF2, ConLecheX86.F2.Flush.ZeroSide.oT2mBase,
    ConLecheX86.F2.Flush.ZeroSide.oT2mMask, ConLecheX86.F2.Flush.ZeroSide.oT2mCount,
    ConLecheX86.F2.Flush.ZeroSide.oT1mBase, ConLecheX86.F2.Flush.ZeroSide.oT1mMask,
    ConLecheX86.F2.Flush.ZeroSide.oT1mCount,
      ConLecheX86.Prove.Cap16.ZeroSide.ZsArgs.wrWords', ConLecheX86.Prove.Cap16.ZeroSide.ZsArgs.roWords,
      ConLecheX86.Prove.Cap16.ZeroSide.ZsArgsJ.roWordsJ, ConLecheX86.Prove.Cap16.ZeroSide.Area.zeroed,
      ConLecheX86.Prove.Cap16.ZeroSide.Area.cells, restOf, zsOf, ghost,
      ConLecheX86.F2.Prove.Cap16.DataCM.dataCM, ConLecheX86.F2.Prove.Cap16.PartStep.afterG,
      ConLecheX86.F2.Prove.Cap16.DataCM.wOfCM, ConLecheX86.Prove.Env.EnvCells,
      ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR, ConLecheX86.F2.Prove.F9.IfaceWhole.topW,
      ConLecheX86.Prove.Cap16.ScanCell, ConLecheX86.Prove.Cap16.PromoTopCell,
      ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.Cap16.O_PROMO_LIMIT,
      ConLecheX86.Prove.Cap16.O_ENV_SCAN, ConLecheX86.Prove.Cap16.ZeroSide.oWalkGen,
      ConLecheX86.Prove.Cap16.ZeroSide.oXrecTop, ConLecheX86.Prove.Cap16.ZeroSide.oXmapCount,
      ConLecheX86.Prove.Cap16.ZeroSide.oPnN, ConLecheX86.Prove.Cap16.ZeroSide.oPnNext,
      ConLecheX86.Prove.Cap16.ZeroSide.oArenaTop, ConLecheX86.Prove.Cap16.ZeroSide.oArenaLimit,
      ConLecheX86.Prove.Cap16.ZeroSide.oFlushN, ConLecheX86.Prove.Cap16.ZeroSide.oXmapMask,
      ConLecheX86.Prove.Cap16.ZeroSide.oXrecLimit, ConLecheX86.Prove.Cap16.ZeroSide.oXmapBase,
      ConLecheX86.Prove.Cap16.ZeroSide.oXrecBase, ConLecheX86.Prove.Cap16.ZeroSide.oPairBase,
      ConLecheX86.Prove.Cap16.ZeroSide.oPairMask, ConLecheX86.Prove.Cap16.ZeroSide.oRuletBase,
      ConLecheX86.Prove.Cap16.ZeroSide.oRuletMask, ConLecheX86.Prove.Cap16.ZeroSide.oLeqvBase,
      ConLecheX86.Prove.Cap16.ZeroSide.oLeqvMask, ConLecheX86.Prove.Cap16.ZeroSide.oInstBase,
      ConLecheX86.Prove.Cap16.ZeroSide.oInstMask, ConLecheX86.Prove.Cap16.ZeroSide.oWalkBase,
      ConLecheX86.Prove.Cap16.ZeroSide.oScrBase, ConLecheX86.Prove.Cap16.ZeroSide.oArenaEnd,
      ConLecheX86.Prove.Cap16.ZeroSide.oLocalBase, ConLecheX86.Prove.Cap16.ZeroSide.oLocalMask,
      ConLecheX86.Prove.Cap16.ZeroSide.oLbvBase, ConLecheX86.F2.Prove.View.KeptW.lbvI,
      ConLecheX86.Prove.F5.Read.LbvImg.cells, ConLecheX86.Prove.F5.Read.sLbvBase,
      ConLecheX86.Prove.Kept.XCells, ConLecheX86.Prove.Kept.PairCells, ConLecheX86.Prove.Kept.LGCells,
      ConLecheX86.Prove.Kept.LCells, ConLecheX86.Prove.Kept.DCells, ConLecheX86.Prove.View.oRuleB,
      ConLecheX86.Prove.View.oRuleM, ConLecheX86.Prove.View.oRuleS, ConLecheX86.Prove.View.oLeqvB,
      ConLecheX86.Prove.View.oLeqvM, ConLecheX86.Prove.View.oLeqvS,
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.Prove.Store.StoreCells2,
      ConLecheX86.Model.Layout.S_SCR_BASE, ConLecheX86.Model.Layout.S_SCR_MARK,
      ConLecheX86.Model.Layout.S_TAPP_MARK, ConLecheX86.Model.Layout.S_TLAM_MARK,
      ConLecheX86.Model.Layout.S_TPI_MARK, ConLecheX86.Model.Layout.S_TGEN_MARK,
      ConLecheX86.Model.Layout.S_FLUSH_N, ConLecheX86.Model.Layout.S_PROMO_TOP,
      ConLecheX86.Model.Layout.S_PROMO_LIMIT, ConLecheX86.Model.Layout.S_SMALL,
      ConLecheX86.Model.Layout.S_ARENA_END, ConLecheX86.Model.Layout.S_ENV_SCAN,
      ConLecheX86.Model.Layout.S_INST_MASK, ConLecheX86.Model.Layout.S_INST_BASE,
      ConLecheX86.F2.Prove.Cap16.ZeroJoin.afterImg_ws, ConLecheX86.F2.Prove.Cap16.ZeroJoin.afterImg_top,
      ConLecheX86.F2.Prove.Cap16.ZeroJoin.afterImg_limit, ConLecheX86.F2.Prove.Cap16.ZeroJoin.afterImg_tapp,
      ConLecheX86.F2.Prove.Cap16.ZeroJoin.afterImg_tlam, ConLecheX86.F2.Prove.Cap16.ZeroJoin.afterImg_tpi,
      List.length_replicate, hscr, ofNat_toNat, h88, hlz, hspare,
      ConLecheX86.Prove.Kept.XImg.n, ConLecheX86.Prove.Kept.PairImg.n,
      ← ConLecheX86.Hand.KeptTblArea.tblArea_join_zero hgeo, ConLecheX86.F2.Compose.OuterCap.capWords,
      ConLecheX86.F2.Prove.View.irTailW, ConLecheX86.F2.Prove.Kept.MemoTable.tblAll,
      ConLecheX86.F2.Prove.Kept.MemoTable.tblCells, ConLecheX86.F2.Prove.Kept.MemoTable.tbl1Cells,
      ConLecheX86.F2.Prove.Kept.MemoTable.tbl2Cells, ConLecheX86.F2.Prove.Kept.MemoTable.tbl3Cells, tag_zero, ConLecheX86.Hand.KeptTblArea.zeroImg_base, ConLecheX86.Hand.KeptTblArea.zeroImg_slot,
    ConLecheX86.Hand.KeptTblArea.zeroImg_mask, ConLecheX86.Hand.KeptTblArea.zeroImg_zmask,
    ConLecheX86.Hand.KeptTblArea.zeroImg_mask2, ConLecheX86.Hand.KeptTblArea.zeroImg_base2,
    ConLecheX86.Hand.KeptTblArea.zeroImg_ws, ConLecheX86.Hand.KeptTblArea.zeroImg_ws2, ws3_zero,
    ConLecheX86.F2.Prove.Kept.MemoTable.tblRest, ConLecheX86.F2.Prove.Kept.MemoTable.frCells, ConLecheX86.Hand.KeptTblArea.zeroImg_fr,
    ConLecheX86.F2.Prove.Kept.MemoTable.frZero, frXs_cells_at, frCtx_cells_zero, frAsk_cells_zero S hrk, num_zero, ConLecheX86.Hand.Kept.FrXs.zero, ConLecheX86.Hand.Kept.FrLpu.zero,
    ConLecheX86.Hand.Kept.FrLpu.cells, frLx_cells_zeros, ConLecheX86.Hand.Kept.FrLpu.dictCells,
    ConLecheX86.Hand.Kept.FrLpu.cells1, ConLecheX86.Hand.Kept.FrLpu.cells2,
    ConLecheX86.Hand.Kept.FrLpu.dict2Cells, ← cnt2_at, ← ConLecheX86.Hand.Kept.FrLpu.tbl2_addr,
    ← ConLecheX86.Hand.Kept.FrLpu.cnt_addr, ← ConLecheX86.Hand.Kept.FrLpu.tbl_addr, sepConj_emp]
    ac_rfl)))

/-- `1 ≤ 2 ^ n`, under whichever name the toolchain has. -/
theorem one_le_two_pow (n : Nat) : 1 ≤ 2 ^ n := by
  first
  | exact Nat.two_pow_pos n
  | exact Nat.one_le_two_pow
  | exact Nat.pos_pow_of_pos n (by lia)
  | simp

/-- One area's `Area.OK` from its three facts, in the shape the view states them. -/
theorem area_ok {p : BitVec 64} {ws : List (BitVec 64)} (hal : p.toNat % 8 = 0)
    (hm : ∃ m : Nat, 1 ≤ m ∧ ws.length = 8 * m) (hw : p.toNat + 8 * ws.length ≤ 2 ^ 64) :
    Area.OK ⟨p, ws⟩ := ⟨hal, hm, hw⟩

/-- `2 ^ lg` is a positive multiple of eight for `3 ≤ lg` (XMAP: one word per slot). -/
theorem pow_eight (lg : Nat) (h : 3 ≤ lg) : ∃ m : Nat, 1 ≤ m ∧ 2 ^ lg = 8 * m := by
  refine ⟨2 ^ (lg - 3), one_le_two_pow _, ?_⟩
  have h8 : (8 : Nat) = 2 ^ 3 := by first | rfl | decide | simp
  have hsplit : lg = 3 + (lg - 3) := by lia
  rw [h8, ← Nat.pow_add, ← hsplit]

/-- `c * 2 ^ lg` is a positive multiple of eight when `c` words per slot already make eight at `lg = j`
(PAIR and T15: four words per slot, `j = 1`; the side tables: two words, `j = 2`). -/
theorem eight_mul (c j lg : Nat) (h8 : c * 2 ^ j = 8) (hj : j ≤ lg) :
    ∃ m : Nat, 1 ≤ m ∧ c * 2 ^ lg = 8 * m := by
  refine ⟨2 ^ (lg - j), one_le_two_pow _, ?_⟩
  have hsplit : lg = j + (lg - j) := by lia
  rw [← h8, Nat.mul_assoc, ← Nat.pow_add, ← hsplit]

/-- `BitVec.ofNat` keeps a number below `2 ^ 64`. -/
theorem toNat_ofNat_of_lt {v : Nat} (h : v < 2 ^ 64) : (BitVec.ofNat 64 v).toNat = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A left shift of a word that does not overflow (the X-record limit, `S_XREC_LIMIT << 5`). -/
theorem shl_ofNat (v k : Nat) (hv : v < 2 ^ 64) (h : v * 2 ^ k < 2 ^ 64) :
    (BitVec.ofNat 64 v <<< k).toNat = v * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, toNat_ofNat_of_lt hv, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

/-- **The mask equation of a power-of-two table**: the text's `((mask >> k) + 1) << k` on the mask word
`(2 ^ lg - 1) * c`, where `c = 2 ^ k` is one slot's byte count, is `c * 2 ^ lg` - the area's bytes. Used at
`k = 3`, `k = 5` (PAIR, T15) and `k = 4` (RULET, LEQV). -/
theorem mask_pow {c : Nat} (lg k : Nat) (hc : c = 2 ^ k) (h : lg + k ≤ 63) :
    (((BitVec.ofNat 64 ((2 ^ lg - 1) * c) >>> k) + 1#64) <<< k).toNat = c * 2 ^ lg := by
  subst hc
  have hk : 0 < 2 ^ k := one_le_two_pow k
  have hlg : 0 < 2 ^ lg := one_le_two_pow lg
  have hsum : 2 ^ lg * 2 ^ k = 2 ^ (lg + k) := (Nat.pow_add 2 lg k).symm
  have hle : (2 : Nat) ^ (lg + k) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by lia) h
  have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := by lia
  have hfin : 2 ^ lg * 2 ^ k < 2 ^ 64 := by rw [hsum]; exact Nat.lt_of_le_of_lt hle h63
  have hmlt : (2 ^ lg - 1) * 2 ^ k < 2 ^ 64 := by
    have hb : (2 ^ lg - 1) * 2 ^ k ≤ 2 ^ lg * 2 ^ k := by
      first
      | exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      | exact Nat.mul_le_mul_right (Nat.sub_le _ _)
      | exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_refl _)
    exact Nat.lt_of_le_of_lt hb hfin
  have hlg64 : (2 : Nat) ^ lg < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.pow_le_pow_right (by lia) (Nat.le_add_right lg k)) hle) h63
  have hdiv : (2 ^ lg - 1) * 2 ^ k / 2 ^ k = 2 ^ lg - 1 := by
    first
    | exact Nat.div_eq_of_eq_mul_left hk rfl
    | exact Nat.mul_div_cancel hk _
    | (rw [Nat.mul_comm]; exact Nat.mul_div_cancel_left _ hk)
    | (rw [Nat.mul_comm]; exact Nat.mul_div_cancel_left hk _)
    | simp [Nat.mul_div_cancel_left, Nat.mul_div_cancel, Nat.two_pow_pos]
  have h1 : (BitVec.ofNat 64 ((2 ^ lg - 1) * 2 ^ k) >>> k).toNat = 2 ^ lg - 1 := by
    rw [BitVec.toNat_ushiftRight, toNat_ofNat_of_lt hmlt, Nat.shiftRight_eq_div_pow, hdiv]
  have h2 : ((BitVec.ofNat 64 ((2 ^ lg - 1) * 2 ^ k) >>> k) + 1#64).toNat = 2 ^ lg := by
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by lia),
      show 2 ^ lg - 1 + 1 = 2 ^ lg by lia, Nat.mod_eq_of_lt hlg64]
  rw [BitVec.toNat_shiftLeft, h2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hfin]
  exact Nat.mul_comm _ _

/-- **`ZeroCMJ.args_of` at this instance**: the eighteen clauses of `ZsArgsOKJ` at the ghost `zsOf`. The
hypotheses are the view's own structures plus the geometry listed in the section head. -/
theorem argsOfJ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L))
    (hx : ConLecheX86.Prove.Kept.XOK w.g.w.kept.x)
    (hp : ConLecheX86.Prove.Kept.PairOK w.g.w.kept.p)
    (hr : ConLecheX86.Prove.Kept.DOK w.g.w.kept.rule)
    (hq : ConLecheX86.Prove.Kept.DOK w.g.w.kept.leqv)
    (hl : ConLecheX86.Prove.Kept.LOK w.g.w.kept.l)
    (hwalk : w.g.w.kept.walk.length = ConLecheX86.Prove.Walk.aWords)
    (hwfit : w.g.w.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64)
    (hlbvLen : w.g.w.kept.lbv.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (hlbvFit : w.g.w.kept.lbvB.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64)
    (hInst : ConLecheX86.F2.Prove.Kept.MemoTable.TblGeom w.g.w.kept.mem)
    (hg : ConLecheX86.F2.Prove.View.KeptGeomOK w.g.w.kept.x w.g.w.kept.p w.g.w.kept.rule
      w.g.w.kept.leqv w.g.w.kept.l w.g.w.kept.lbvB w.g.w.kept.wb w.g.w.kept.t1m w.g.w.kept.t2m) :
    ZsArgsOKJ (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgsJ := by
  have hr1 : 1 ≤ w.g.w.kept.x.rlim := Nat.le_trans hx.top_pos hx.top_le
  have hxl : w.g.w.kept.x.lg ≤ 31 := hx.lg_le
  have hrlim : w.g.w.kept.x.rlim ≤ 2 ^ 29 := hx.rlim_le
  have hpl : w.g.w.kept.p.lg ≤ 26 := hp.lg_le
  have hrl : w.g.w.kept.rule.lg ≤ 56 := hr.lg_le
  have hql : w.g.w.kept.leqv.lg ≤ 56 := hq.lg_le
  have hll : w.g.w.kept.l.lg ≤ 22 := hl.lg_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hwalk, hwfit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact area_ok (p := w.g.w.kept.x.mbase) (ws := w.g.w.kept.x.slots) hg.align_xm
      (by rw [hx.len]; exact pow_eight _ hg.lg_xm) (Nat.le_of_lt hx.mwrap)
  · refine area_ok (p := w.g.w.kept.x.rbase) (ws := w.g.w.kept.x.recs) hg.align_xr ?_
      (Nat.le_of_lt hx.rwrap)
    rw [hx.rlen]
    obtain ⟨j, hj⟩ := hg.rlim_even
    exact ⟨j, by lia, by lia⟩
  · exact area_ok (p := w.g.w.kept.p.base) (ws := w.g.w.kept.p.ws) hg.align_pair
      (by rw [hp.len]; exact eight_mul 4 1 _ (by first | rfl | decide | simp) hg.lg_pair)
      (Nat.le_of_lt hp.wrap)
  · exact area_ok (p := w.g.w.kept.rule.base) (ws := w.g.w.kept.rule.ws) hg.align_rule
      (by rw [hr.len]; exact eight_mul 2 2 _ (by first | rfl | decide | simp) hg.lg_rule) (Nat.le_of_lt hg.wrap_rule)
  · exact area_ok (p := w.g.w.kept.leqv.base) (ws := w.g.w.kept.leqv.ws) hg.align_leqv
      (by rw [hq.len]; exact eight_mul 2 2 _ (by first | rfl | decide | simp) hg.lg_leqv) (Nat.le_of_lt hg.wrap_leqv)
  · exact area_ok (p := w.g.w.kept.mem.base) (ws := w.g.w.kept.mem.ws ++ w.g.w.kept.mem.ws2)
      (ConLecheX86.Hand.KeptTblArea.geom_area_align hInst) (ConLecheX86.Hand.KeptTblArea.geom_area_len hInst)
      (ConLecheX86.Hand.KeptTblArea.geom_area_fit hInst)
  · exact area_ok (p := w.g.w.kept.l.base) (ws := w.g.w.kept.l.ws) hg.align_loc
      (by rw [hl.len]; exact eight_mul 4 1 _ (by first | rfl | decide | simp) hg.lg_loc)
      (Nat.le_of_lt hl.wrap)
  · refine area_ok (p := w.g.w.kept.lbvB) (ws := w.g.w.kept.lbv) hg.align_lbv ?_
      (by rw [hlbvLen]; exact hlbvFit)
    rw [hlbvLen]
    refine ⟨2 ^ 20, one_le_two_pow _, ?_⟩
    first
    | simp [ConLecheX86.Prove.F5.Read.lbvWords, ConLecheX86.Prove.F5.Read.lbvSlots]
    | rfl
    | decide
  · refine Eq.trans (mask_pow w.g.w.kept.x.lg 3 (by first | rfl | decide | simp) (by lia)) ?_
    simp only [zsOf, Area.n, hx.len, ConLecheX86.Prove.Kept.XImg.n]
    try lia
  · refine Eq.trans (shl_ofNat w.g.w.kept.x.rlim 5 (by lia) (by lia)) ?_
    simp only [zsOf, Area.n, hx.rlen]
    try lia
  · refine Eq.trans (mask_pow w.g.w.kept.p.lg 5 (by first | rfl | decide | simp) (by lia)) ?_
    simp only [zsOf, Area.n, hp.len, ConLecheX86.Prove.Kept.PairImg.n]
    try lia
  · refine Eq.trans (mask_pow w.g.w.kept.rule.lg 4 (by first | rfl | decide | simp) (by lia)) ?_
    simp only [zsOf, Area.n, hr.len]
    try lia
  · refine Eq.trans (mask_pow w.g.w.kept.leqv.lg 4 (by first | rfl | decide | simp) (by lia)) ?_
    simp only [zsOf, Area.n, hq.len]
    try lia
  · refine Eq.trans (ConLecheX86.Hand.KeptTblArea.geom_zmask_eq hInst) ?_
    simp only [zsOf, Area.n]
    try lia
  · refine Eq.trans (mask_pow w.g.w.kept.l.lg 5 (by first | rfl | decide | simp) (by lia)) ?_
    simp only [zsOf, Area.n, hl.len]
    try lia
  · simp only [zsOf, Area.n, hlbvLen]
    first
    | simp [ConLecheX86.Prove.F5.Read.lbvWords, ConLecheX86.Prove.F5.Read.lbvSlots]
    | rfl
    | decide

/-- **The mask equation of a side table**: the text sizes T2M and T1M as `mask + 8` on the mask word
`(2 ^ lg - 1) * 8` that `SideCells` holds, and that is `8 * 2 ^ lg`, the table's bytes, below `2 ^ 64` for
`lg ≤ 31` (`SideOK.lg_le`). -/
theorem mask8 (lg : Nat) (h : lg ≤ 31) :
    (BitVec.ofNat 64 ((2 ^ lg - 1) * 8) + 8#64).toNat = 8 * 2 ^ lg := by
  have hp : 1 ≤ 2 ^ lg := one_le_two_pow lg
  have hle : 2 ^ lg ≤ 2 ^ 31 := Nat.pow_le_pow_right (by lia) h
  have h31 : (2 : Nat) ^ 31 = 2147483648 := by first | rfl | decide
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by first | rfl | decide
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64]
  lia

theorem argsOf (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L))
    (hx : ConLecheX86.Prove.Kept.XOK w.g.w.kept.x)
    (hp : ConLecheX86.Prove.Kept.PairOK w.g.w.kept.p)
    (hr : ConLecheX86.Prove.Kept.DOK w.g.w.kept.rule)
    (hq : ConLecheX86.Prove.Kept.DOK w.g.w.kept.leqv)
    (hl : ConLecheX86.Prove.Kept.LOK w.g.w.kept.l)
    (hwalk : w.g.w.kept.walk.length = ConLecheX86.Prove.Walk.aWords)
    (hwfit : w.g.w.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64)
    (hlbvLen : w.g.w.kept.lbv.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (hlbvFit : w.g.w.kept.lbvB.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64)
    (hInst : ConLecheX86.F2.Prove.Kept.MemoTable.TblGeom w.g.w.kept.mem)
    (hg : ConLecheX86.F2.Prove.View.KeptGeomOK w.g.w.kept.x w.g.w.kept.p w.g.w.kept.rule
      w.g.w.kept.leqv w.g.w.kept.l w.g.w.kept.lbvB w.g.w.kept.wb w.g.w.kept.t1m w.g.w.kept.t2m)
    (hs1 : ConLecheX86.Prove.Store.SideOK w.g.w.kept.t1m)
    (hs2 : ConLecheX86.Prove.Store.SideOK w.g.w.kept.t2m) :
    ZsArgsOKF2 (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgsF2 := by
  refine ⟨argsOfJ M F11 Front Lw L W S B d s' g' w hx hp hr hq hl hwalk hwfit hlbvLen hlbvFit hInst hg,
    ?_, ?_, ?_, ?_⟩
  · exact area_ok (p := w.g.w.kept.t2m.base) (ws := w.g.w.kept.t2m.slots) hg.align_t2m
      (by rw [hs2.len]; exact pow_eight _ hg.lg_t2m) (Nat.le_of_lt hs2.wrap)
  · exact area_ok (p := w.g.w.kept.t1m.base) (ws := w.g.w.kept.t1m.slots) hg.align_t1m
      (by rw [hs1.len]; exact pow_eight _ hg.lg_t1m) (Nat.le_of_lt hs1.wrap)
  · show (BitVec.ofNat 64 ((w.g.w.kept.t2m.n - 1) * 8) + 8#64).toNat = 8 * w.g.w.kept.t2m.slots.length
    rw [hs2.len]
    unfold ConLecheX86.Prove.Store.SideImg.n
    exact mask8 _ hs2.lg_le
  · show (BitVec.ofNat 64 ((w.g.w.kept.t1m.n - 1) * 8) + 8#64).toNat = 8 * w.g.w.kept.t1m.slots.length
    rw [hs1.len]
    unfold ConLecheX86.Prove.Store.SideImg.n
    exact mask8 _ hs1.lg_le

theorem argsOfE7 (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) {fe : EnvV} {σ : RState}
    (h2 : ZsArgsOKF2 (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgsF2)
    (hacc : ConLecheX86.Hand.Kept.FrLpu.Acc S w.g.w.kept.mem.fr.lpu)
    (hok : ConLecheX86.Hand.Kept.FrLpu.OK fe σ w.g.w.kept.mem.fr.lpu) :
    ZsArgsOKE7 (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgsE7 S :=
  ⟨h2, hacc.tblOK hok, ConLecheX86.Hand.Kept.FrLpu.tblArea_n S hok.2.1⟩

/-- **The level-parameter table's access facts**, out of the kept tables' write grants: the last conjunct of
`keptAccW` is the kept memo field's `MemAcc`, whose second half is the free range's `FrAcc`, whose first is the
tenant's. -/
theorem lpuAccOf {S B : BitVec 64} {k : ConLecheX86.F2.Prove.View.KeptW}
    (hK : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) :
    ConLecheX86.Hand.Kept.FrLpu.Acc S k.mem.fr.lpu := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hmem⟩ := hK
  exact hmem.2.1

/-- **The level memo's access facts**, out of the kept tables' write grants: the free range's `FrAcc`, whose
second half is the tenant's. -/
theorem lxAccOf {S B : BitVec 64} {k : ConLecheX86.F2.Prove.View.KeptW}
    (hK : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) :
    ConLecheX86.Hand.Kept.FrLx.Acc S k.mem.fr.lx := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hmem⟩ := hK
  exact hmem.2.2.1

/-- **WSC's access facts**, out of the kept tables' write grants: the free range's `FrAcc`, whose third part is
the tenant's. -/
theorem wscAccOf {S B : BitVec 64} {k : ConLecheX86.F2.Prove.View.KeptW}
    (hK : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) :
    ConLecheX86.Hand.Kept.FrWsc.Acc S k.mem.fr.wsc := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hmem⟩ := hK
  exact hmem.2.2.2.1

/-- **LLQ's access facts**, out of the kept tables' write grants: the free range's `FrAcc`, whose fourth part is
the tenant's. -/
theorem llqAccOf {S B : BitVec 64} {k : ConLecheX86.F2.Prove.View.KeptW}
    (hK : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) :
    ConLecheX86.Hand.Kept.FrLlq.Acc S k.mem.fr.llq := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hmem⟩ := hK
  exact hmem.2.2.2.2.1

/-- What `cap_zero_words` needs of the level memo's area (`Area.OK`), at the window's first byte: from an
8-aligned state block whose window does not wrap, and the area's `2^22` words. -/
theorem lxArea_OK {S : BitVec 64} {ws : List (BitVec 64)} (hw : ws.length = ConLecheX86.Hand.Lx.lxWordsN)
    (hS : S.toNat % 8 = 0)
    (hb : S.toNat + ConLecheX86.Hand.Kept.FrLx.WIN_BASE + 8 * ConLecheX86.Hand.Kept.FrLx.WIN_WORDS ≤ 2 ^ 64) :
    (⟨ConLecheX86.Hand.Kept.FrLx.lxBase S, ws⟩ : Area).OK := by
  have hp : (ConLecheX86.Hand.Kept.FrLx.lxBase S).toNat = S.toNat + ConLecheX86.Hand.Kept.FrLx.WIN_BASE := by
    show (S + BitVec.ofNat 64 ConLecheX86.Hand.Kept.FrLx.WIN_BASE).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold ConLecheX86.Hand.Kept.FrLx.WIN_BASE ConLecheX86.Hand.Kept.FrLx.WIN_WORDS at hb
    unfold ConLecheX86.Hand.Kept.FrLx.WIN_BASE
    omega
  refine ⟨?_, ⟨524288, by decide, ?_⟩, ?_⟩
  · show (ConLecheX86.Hand.Kept.FrLx.lxBase S).toNat % 8 = 0
    rw [hp]; unfold ConLecheX86.Hand.Kept.FrLx.WIN_BASE; lia
  · show ws.length = 8 * 524288
    rw [hw]
  · show (ConLecheX86.Hand.Kept.FrLx.lxBase S).toNat + 8 * ws.length ≤ 2 ^ 64
    rw [hp, hw]
    unfold ConLecheX86.Hand.Kept.FrLx.WIN_BASE ConLecheX86.Hand.Kept.FrLx.WIN_WORDS at hb
    unfold ConLecheX86.Hand.Kept.FrLx.WIN_BASE ConLecheX86.Hand.Lx.lxWordsN
    omega

/-- **`ZeroCMF2.args_of` at this instance**: `ZsArgsOKLX` at the ghost `zsOf`: the clauses of `zsCE7`
(`argsOfE7`), the level memo's `Area.OK` (from the tenant's access facts, which hold the window's no-wrap, the
first tenant's, which hold the state block's alignment, and the tenant's clause, which holds the area's length)
and its byte count `C_LX_BYTES`. -/
theorem argsOfLX (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) {fe : EnvV} {σ : RState}
    (h7 : ZsArgsOKE7 (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgsE7 S)
    (hacc : ConLecheX86.Hand.Kept.FrLpu.Acc S w.g.w.kept.mem.fr.lpu)
    (hxacc : ConLecheX86.Hand.Kept.FrLx.Acc S w.g.w.kept.mem.fr.lx)
    (hxok : ConLecheX86.Hand.Kept.FrLx.OK fe σ w.g.w.kept.mem.fr.lx) :
    ZsArgsOKLX (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgsLX S := by
  refine ⟨h7, lxArea_OK hxok.1 hacc.al hxacc.2, ?_⟩
  show 8 * w.g.w.kept.mem.fr.lx.lxws.length = ConLecheX86.Hand.Flush.ZeroSideLX.cLxBytes
  rw [hxok.1]; rfl

/-- **The clauses of `zsCLX8` at this instance**: `ZsArgsOKLX8` at the ghost `zsOf`'s part of `zsCLX8`: the
clauses of `zsCLX` (`argsOfLX`), for each of WSC and LLQ its table's `Area.OK` (from the tenant's access facts, which hold the
state block's alignment and the no-wrap, and its clause, which holds the table's length) and its byte count
`2^24`, and the same of the first tenant's side table with its byte count `2^22`. -/
theorem argsOfLX8 (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) {fe : EnvV} {σ : RState}
    (hlx : ZsArgsOKLX (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgsLX S)
    (hwacc : ConLecheX86.Hand.Kept.FrWsc.Acc S w.g.w.kept.mem.fr.wsc)
    (hwok : ConLecheX86.Hand.Kept.FrWsc.OK fe σ w.g.w.kept.mem.fr.wsc)
    (hqacc : ConLecheX86.Hand.Kept.FrLlq.Acc S w.g.w.kept.mem.fr.llq)
    (hqok : ConLecheX86.Hand.Kept.FrLlq.OK fe σ w.g.w.kept.mem.fr.llq)
    (hpacc : ConLecheX86.Hand.Kept.FrLpu.Acc S w.g.w.kept.mem.fr.lpu)
    (hpok : ConLecheX86.Hand.Kept.FrLpu.OK fe σ w.g.w.kept.mem.fr.lpu) :
    ZsArgsOKLX8 (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgsLX8 S :=
  ⟨hlx, hwacc.tblOK hwok, ConLecheX86.Hand.Kept.FrWsc.tblArea_n S hwok.1, hqacc.tblOK hqok,
    ConLecheX86.Hand.Kept.FrLlq.tblArea_n S hqok.1, hpacc.tbl2OK hpok,
    ConLecheX86.Hand.Kept.FrLpu.tbl2Area_n S hpok.ws2Len⟩

/-- **PWM's access facts**, out of the kept tables' write grants: the free range's `FrAcc`, whose fifth part is the
tenant's. -/
theorem pwmAccOf {S B : BitVec 64} {k : ConLecheX86.F2.Prove.View.KeptW}
    (hK : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) :
    ConLecheX86.Hand.Kept.FrPwm.Acc S k.mem.fr.pwm := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hmem⟩ := hK
  exact hmem.2.2.2.2.2.1

/-- **LONGV's access facts**, out of the kept tables' write grants: the third part of the kept memo tables' `TblAcc`. -/
theorem longAccOf {S B : BitVec 64} {k : ConLecheX86.F2.Prove.View.KeptW}
    (hK : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) :
    ConLecheX86.F2.Prove.Kept.MemoTable.LongAcc S := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hmem⟩ := hK
  exact hmem.1.2.2.1

theorem longArea_OK {S : BitVec 64} {ws : List (BitVec 64)} (hw : ws.length = 18944)
    (ha : ConLecheX86.F2.Prove.Kept.MemoTable.LongAcc S) : (⟨S + 2490368#64, ws⟩ : Area).OK := by
  obtain ⟨-, hb, hS⟩ := ha
  have hp : (S + 2490368#64).toNat = S.toNat + 2490368 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine area_ok ?_ ⟨2368, by decide, by rw [hw]⟩ ?_
  · rw [hp]; lia
  · rw [hp, hw]; omega

/-- The same of FMASK, which stands below the level-parameter table, and its 32,768 words. -/
theorem maskArea_OK {S : BitVec 64} {ws : List (BitVec 64)} (hw : ws.length = 32768) (hS : S.toNat % 8 = 0)
    (hfit : S.toNat + ConLecheX86.Hand.Kept.FrLpu.tblOff ≤ 2 ^ 64) : (⟨S + 2850816#64, ws⟩ : Area).OK := by
  have hW : 3112960 ≤ ConLecheX86.Hand.Kept.FrLpu.tblOff := by decide
  have hp : (S + 2850816#64).toNat = S.toNat + 2850816 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  refine area_ok ?_ ⟨4096, by decide, by rw [hw]⟩ ?_
  · rw [hp]; lia
  · rw [hp, hw]; omega

/-- **The states' table's access facts**, out of the kept tables' write grants: the free range's `FrAcc`, whose last part is
the eighth tenant's. -/
theorem askAccOf {S B : BitVec 64} {k : ConLecheX86.F2.Prove.View.KeptW}
    (hK : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) :
    ConLecheX86.Hand.Kept.FrAsk.Acc S k.mem.fr.ask := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hmem⟩ := hK
  exact hmem.2.2.2.2.2.2.2.2.1

/-- What `cap_zero_words` needs of the states' table (`Area.OK`), and its byte count: the base is 8-aligned (`FrAsk.Acc`), the
table has its 4,194,304 words and does not wrap (`FrAsk.TabOK`). -/
theorem askArea_OK {g : Nat → Option ConLecheX86.Model.AskSlot} {f : ConLecheX86.Hand.Kept.FrAsk.Img} (hal : f.base.toNat % 8 = 0)
    (hok : ConLecheX86.Hand.Kept.FrAsk.TabOK g f) : (⟨f.base, f.ws⟩ : Area).OK ∧ (⟨f.base, f.ws⟩ : Area).n = 33554432 := by
  have hl : f.ws.length = 4194304 := hok.2.1.trans ConLecheX86.Hand.Kept.FrAsk.ASK_WORDS_eq
  refine ⟨area_ok hal ⟨524288, by decide, hl⟩ (Nat.le_of_lt hok.2.2), ?_⟩
  show 8 * f.ws.length = 33554432
  rw [hl]

/-- What `cap_zero_words` needs of the kept answers about recursors, which stand below the level memo's window, with the heads that come back behind them, and
their 135,168 words. -/
theorem rkArea_OK {S : BitVec 64} {ws : List (BitVec 64)} (hw : ws.length = 135168) (hS : S.toNat % 8 = 0)
    (hb : S.toNat + ConLecheX86.Hand.Kept.FrLx.WIN_BASE + 8 * ConLecheX86.Hand.Kept.FrLx.WIN_WORDS ≤ 2 ^ 64) : (⟨S + 56623104#64, ws⟩ : Area).OK := by
  unfold ConLecheX86.Hand.Kept.FrLx.WIN_BASE ConLecheX86.Hand.Kept.FrLx.WIN_WORDS at hb
  have hp : (S + 56623104#64).toNat = S.toNat + 56623104 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine area_ok ?_ ⟨16896, by decide, by rw [hw]⟩ ?_
  · rw [hp]; lia
  · rw [hp, hw]; omega

theorem argsOfPW (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) {fe : EnvV} {σ : RState}
    (hlx8 : ZsArgsOKLX8 (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgsLX8 S)
    (hmacc : ConLecheX86.Hand.Kept.FrPwm.Acc S w.g.w.kept.mem.fr.pwm)
    (hmok : ConLecheX86.Hand.Kept.FrPwm.OK fe σ w.g.w.kept.mem.fr.pwm)
    (hlacc : ConLecheX86.F2.Prove.Kept.MemoTable.LongAcc S)
    (hl3 : w.g.w.kept.mem.ws3.length = 18432) (hlf : w.g.w.kept.mem.fr.ctx.fv.length = 1024) (hpacc : ConLecheX86.Hand.Kept.FrLpu.Acc S w.g.w.kept.mem.fr.lpu)
    (hlm : w.g.w.kept.mem.fr.xs.mask.length = 32768) (haacc : ConLecheX86.Hand.Kept.FrAsk.Acc S w.g.w.kept.mem.fr.ask)
    {slot : Nat → Option ConLecheX86.Model.AskSlot} (haok : ConLecheX86.Hand.Kept.FrAsk.TabOK slot w.g.w.kept.mem.fr.ask)
    (hrk : (w.g.w.kept.mem.fr.ask.rk ++ w.g.w.kept.mem.fr.ask.hot).length = 135168) (hxacc : ConLecheX86.Hand.Kept.FrLx.Acc S w.g.w.kept.mem.fr.lx) :
    ZsArgsOKPW (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgsPW S := by
  refine ⟨hlx8, hmacc.tblOK hmok, ConLecheX86.Hand.Kept.FrPwm.tblArea_n S (ConLecheX86.Hand.Kept.FrPwm.len_of_ok hmok.1),
    ⟨longArea_OK (longFront_len hl3 hlf) hlacc, ?_⟩, maskArea_OK hlm hpacc.al (Nat.le_trans (Nat.le_add_right _ _) hpacc.fit), ?_, (askArea_OK haacc.2.1 haok).1, (askArea_OK haacc.2.1 haok).2,
    rkArea_OK hrk hpacc.al hxacc.2, ?_⟩
  · show 8 * (w.g.w.kept.mem.ws3 ++ ConLecheX86.F2.Prove.Ctx.pairs w.g.w.kept.mem.fr.ctx.fv).length = 151552
    rw [longFront_len hl3 hlf]
  · show 8 * w.g.w.kept.mem.fr.xs.mask.length = 262144
    rw [hlm]
  · show 8 * (w.g.w.kept.mem.fr.ask.rk ++ w.g.w.kept.mem.fr.ask.hot).length = 1081344
    rw [hrk]

theorem endAccOf {S B : BitVec 64} {k : ConLecheX86.F2.Prove.View.KeptW}
    (hK : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) : S.toNat + M.endB ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, hS, -⟩ := hK
  exact hS

theorem argsOfX2 (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (hM : M.OK Lw)
    (hpw : ZsArgsOKPW (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgsPW S)
    (hspare : w.g.w.kept.rule.spare.length = ConLecheX86.F2.Prove.Kept.SecondX.spareLen) (hS : S.toNat + M.endB ≤ 2 ^ 64) :
    ZsArgsOKX2 (zsOf M F11 Front Lw L W S B d s' g' w) S := by
  refine ⟨hpw, hspare, ?_⟩
  have hge := endB_ge3 M Lw hM
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-- **The kept tables' equal state and the rest, out of the stage's pure part.** -/
theorem keptOKOf (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W)
    (promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop)
    (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L))
    (hp : ConLecheX86.F2.Prove.Cap16.PartZero.M3Pure (theFlushCM M F11 Front Lw L DF) W RV
      (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 (ConLecheX86.F2.Prove.F9.IfaceWhole.fvW w.s) w.g.w.img
      w.g.w.kept (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs w.s) :=
  hp.2.2.2.2.2.2.1.1.1.2.2.2.2

/-- **The kept tables' write grants**, from the same pure part at an entry that holds `AccW`. -/
theorem keptAccOf (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W)
    (promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop)
    (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L))
    (hp : ConLecheX86.F2.Prove.Cap16.PartZero.M3Pure (theFlushCM M F11 Front Lw L DF) W RV
      (dataCM M F11 Front Lw L scan) promote S B s' g' w)
    (hA : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B) :
    ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B w.g.w.kept :=
  (hp.2.2.2.2.2.2.1.1.2.1 hA).2.2.2

/-- **The kept memo tables' place**, out of the same pure part (`KeptMore.mem`). -/
theorem tblGeomOf (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W)
    (promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop)
    (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L))
    (hp : ConLecheX86.F2.Prove.Cap16.PartZero.M3Pure (theFlushCM M F11 Front Lw L DF) W RV
      (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    ConLecheX86.F2.Prove.Kept.MemoTable.TblGeom w.g.w.kept.mem :=
  ConLecheX86.F2.Prove.Kept.MemoTable.TblOK.geom
    (keptOKOf M F11 Front Lw L W DF scan RV promote S B s' g' w hp).2.mem.1.1

end

end ConLecheX86.F2.Prove.Cap16.PartZeroCM
