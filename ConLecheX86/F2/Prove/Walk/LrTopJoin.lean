import ConLecheX86.F2.Prove.Walk.LrTopEntry
import ConLecheX86.F2.Prove.Walk.LrTopIdl
import ConLecheX86.F2.Prove.F5c.ILPTopIdl
import ConLecheX86.F2.Prove.F11.Nest.Frame

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c (u32Of)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK)
open ConLecheX86.Hand.Lx (LxOK LxCells LxAcc lxWordsN poolBase poolWs tblWs TblCells PoolCells PoolGot PoolOK lxCells_split)
open ConLecheX86.Hand.Lx.PoolIntern (pm)
open ConLecheX86.F2.Prove.F5c.ILPTop (IdPair lvl_fact rdTagU rdNameU rdU32)

namespace ConLecheX86.F2.Prove.Walk.LrTop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Lr (TopArgs TopPre TopMem topC topF revTop twoTop idle)
open ConLecheX86.F2.Prove.Walk.LrTopWays

variable [XHost] {V : Tables2} {fe : EnvV}

/-- The arena's words, apart. -/
theorem fr_us (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (Z : SepProp) :
    ∃ F, frMem dd x R ra t Z ⊢ X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us ∗ F := by
  refine ⟨?_, ?_⟩
  rotate_left
  · unfold frMem TopMem StoreCells2
    xent

/-- The records' words, apart. -/
theorem fr_ews (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (Z : SepProp) :
    ∃ F, frMem dd x R ra t Z ⊢ (x.e.eb ↦₆₄* x.e.ews) ∗ F := by
  refine ⟨?_, ?_⟩
  rotate_left
  · unfold frMem TopMem EnvCells
    xent

/-- What lies beside the pool. -/
def poolF (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (Z : SepProp) : SepProp :=
  savedMem ra t ∗ (Z ∗ (args4 t (fp t) ∗ ((memRegion (fp t) 8 ∗ (((fp t + 8#64) ↦₆₄ lvAt x t) ∗ (memRegion (fp t + 16#64) 8 ∗ memRegion (fp t + 24#64) 8))) ∗
    (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗
      (((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗
        Range.Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x.toArgs x.top0 x.k0 x.gen x.ws x.c0)) ∗
        (TblCells x.lxb (tblWs x.lxws) ∗ EnvCells t.regs.r14.toBitVec x.e)) ∗ R)))))

theorem fr_pool (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (Z : SepProp) (hl : x.lxws.length = 4194304) :
    frMem dd x R ra t Z = pm t.regs.r14.toBitVec x.lxb (poolWs x.lxws) (poolF dd x R ra t Z) := by
  unfold frMem TopMem LxCells
  rw [lxCells_split x.lxb hl]
  unfold pm poolF PoolCells
  show _ = (((t.regs.r14.toBitVec + 3632#64) ↦₆₄ x.lxb) ∗ _) ∗ _
  rw [show ConLecheX86.Hand.Lx.oLxBase = 3632#64 from rfl]
  ac_rfl

/-- The records' words, apart from what lies beside the pool. -/
theorem poolF_ews (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (Z Q : SepProp) :
    ∃ F, Q ∗ poolF dd x R ra t Z ⊢ (x.e.eb ↦₆₄* x.e.ews) ∗ F := by
  refine ⟨?_, ?_⟩
  rotate_left
  · unfold poolF EnvCells
    xent

/-- The constant's node in the frame, apart from what lies beside the pool. -/
theorem poolF_L (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (Z Q : SepProp) :
    ∃ F, Q ∗ poolF dd x R ra t Z ⊢ ((fp t + 56#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ F := by
  refine ⟨?_, ?_⟩
  rotate_left
  · unfold poolF args4
    xent

/-- The arena's words, apart from what lies beside the pool. -/
theorem poolF_us (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (Z Q : SepProp) :
    ∃ F, Q ∗ poolF dd x R ra t Z ⊢ X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us ∗ F := by
  refine ⟨?_, ?_⟩
  rotate_left
  · unfold poolF StoreCells2
    xent

/-- The stack limit's cell, apart from what lies beside the pool. -/
theorem poolF_lim (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (Z Q : SepProp) :
    ∃ F, Q ∗ poolF dd x R ra t Z ⊢ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ F := by
  refine ⟨?_, ?_⟩
  rotate_left
  · unfold poolF Range.Cells
    xent

/-! ## The call with another pool -/

/-- The ghost values with the pool `pws`. -/
def withPool (x : TopArgs V) (pws : List (BitVec 64)) : TopArgs V := { x with lxws := tblWs x.lxws ++ pws }

/-- What holds of the ghost values holds with a grown pool. -/
theorem TopG.withPool {dm dd : Nat} {x : TopArgs V} {t : MachineData} (G : TopG V dm dd x t) {pws : List (BitVec 64)} (hlx : LxOK x.st x.lxb (tblWs x.lxws ++ pws))
    (hna : ConLecheX86.Hand.Lx.NaOK x.nmOf x.lxb (tblWs x.lxws ++ pws)) : TopG V dm dd (LrTop.withPool x pws) t := by
  obtain ⟨⟨hP, hr⟩, h2, h3, h4, h5, h6⟩ := G
  exact ⟨⟨⟨hP.ok, hP.vok, hP.args, hP.closed, hP.view, hP.link, hP.o0, hP.us0, hP.rec_, hP.et, hP.eb, hP.en, hP.lvls, hP.lv, hP.len, hP.wlen, hP.wbase, hP.stamps, hlx, hP.lxb,
    hna, hP.name⟩, hr⟩, h2, h3, h4, h5, h6⟩

theorem WalkCase.withPool {x : TopArgs V} {t : MachineData} (h : WalkCase fe x t) (pws : List (BitVec 64)) : WalkCase fe (LrTop.withPool x pws) t :=
  ⟨h.lp, h.opn, h.ovl, h.k16, h.rng, h.kpos, h.names, h.names32, h.nid, h.find⟩

theorem poolF_with (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (Z : SepProp) (pws : List (BitVec 64)) (hl : x.lxws.length = 4194304) :
    poolF dd (withPool x pws) R ra t Z = poolF dd x R ra t Z := by
  unfold poolF
  rw [show tblWs (withPool x pws).lxws = tblWs x.lxws from ConLecheX86.Hand.Lx.tblWs_append (ConLecheX86.Hand.Lx.tblWs_length hl)]
  rfl

/-! ## Back to the way out, and to the entry -/

/-- The frame below the saved words given back. -/
theorem fr_out (K : KeepSide V fe) {dd : Nat} (h1 : 232 ≤ dd) (hdd : dd < 2 ^ 64) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (kp : Kp)
    (h : ∀ q kw W, kp = .some q kw W → W.length = 6) : frMem dd x R ra t (kp.mem K (fp t)) ⊢
      savedMem ra t ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 32) ∗
        (TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 x.lxws ∗ R)) := by
  have hj := frame_join t h1 hdd
  have hz := kp.region K (fp t) h
  obtain ⟨a8, a16, a24, a32, a40, a48, a56, a64, -⟩ := fp_add t
  have ha : args4 t (fp t) = argsMem t := by
    unfold args4 argsMem
    rw [a32, a40, a48, a56]
    ac_rfl
  have hlow : memRegion (fp t) 8 ∗ (((fp t + 8#64) ↦₆₄ lvAt x t) ∗ (memRegion (fp t + 16#64) 8 ∗ memRegion (fp t + 24#64) 8)) ⊢
      memRegion (t.regs.rsp.toBitVec - 168#64) 32 := by
    rw [region32, a8, a16, a24]
    exact sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))
  rw [a64] at hz
  unfold frMem
  rw [ha]
  generalize TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 x.lxws ∗ R = T
  refine sepConj_mono_right ?_
  refine entails_trans (sepConj_mono hz (sepConj_mono_right (sepConj_mono_left hlow))) ?_
  have e : memRegion (t.regs.rsp.toBitVec - 104#64) 72 ∗ (argsMem t ∗ (memRegion (t.regs.rsp.toBitVec - 168#64) 32 ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗ T))) =
      (memRegion (t.regs.rsp.toBitVec - 104#64) 72 ∗ (argsMem t ∗ (memRegion (t.regs.rsp.toBitVec - 168#64) 32 ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168)))) ∗ T := by
    simp only [sepConj_assoc]
  rw [e]
  exact sepConj_mono_left hj

/-- The saved words given back too: the entry's memory. -/
theorem out_jmp {dd : Nat} (h1 : 232 ≤ dd) (hdd : dd < 2 ^ 64) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    savedMem ra t ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 32) ∗
        (TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 x.lxws ∗ R)) ⊢ jmpMem dd x R ra t := by
  unfold jmpMem savedMem
  generalize TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 x.lxws ∗ R = T
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd = memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 0) from rfl,
    rgn _ (a := 0) (n := 8) (by omega) hdd, rgn _ (a := 0 + 8) (n := 8) (by omega) hdd, rgn _ (a := 0 + 8 + 8) (n := 8) (by omega) hdd,
    rgn _ (a := 0 + 8 + 8 + 8) (n := 8) (by omega) hdd]
  simp only [sepConj_assoc]
  exact sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))))

/-! ## The key's view -/

/-- What lies beside the key's words, the place's word, the key word, the second table and the values. -/
def keyR (K : KeepSide V fe) (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  savedMem ra t ∗ (memRegion (fp t + 128#64) 8 ∗ (args4 t (fp t) ∗ ((memRegion (fp t) 8 ∗ (((fp t + 8#64) ↦₆₄ lvAt x t) ∗ (memRegion (fp t + 16#64) 8 ∗
    memRegion (fp t + 24#64) 8))) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (K.other t.regs.r14.toBitVec x.vi ∗
        ((((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ (((t.regs.r14.toBitVec + 448#64) ↦₆₄ x.top0) ∗ (((t.regs.r14.toBitVec + 456#64) ↦₆₄ x.k0) ∗
          (((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ (((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws)))))) ∗
          ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c0)))) ∗
        ((LxCells t.regs.r14.toBitVec x.lxb x.lxws ∗ EnvCells t.regs.r14.toBitVec x.e) ∗ R))))))

/-- The ghosts of the key's region. -/
def keyA (K : KeepSide V fe) (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t s : MachineData) (c64 c72 : BitVec 64) : LrTopKey.KA :=
  ⟨s, x.vs, x.L, c64, c72, K.mask, K.base, K.ws x.vi, keyR K dd x R ra t⟩

theorem fr_keep (K : KeepSide V fe) (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t s : MachineData) (c64 c72 : BitVec 64) (hok : V.ok x.st x.img x.vi)
    (pl kw : BitVec 64) (W : List (BitVec 64)) :
    frMem dd x R ra t (((fp t + 64#64) ↦₆₄ pl) ∗ (((fp t + 72#64) ↦₆₄ kw) ∗ (((fp t + 80#64) ↦₆₄* W) ∗ memRegion (fp t + 128#64) 8))) =
      LrTopKey.mem (keyA K dd x R ra t s c64 c72) (fp t) t.regs.r14.toBitVec t.regs.rsi.toBitVec W pl kw := by
  unfold frMem TopMem Range.Cells
  rw [K.cells _ hok]
  unfold tabCells LrTopKey.mem LrTopKey.rest keyA keyR
  simp only
  ac_rfl

/-- At the loop's start: some words where nothing is written yet. -/
theorem fr_key (K : KeepSide V fe) (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t s : MachineData) (hok : V.ok x.st x.img x.vi)
    (W : List (BitVec 64)) {m : DataMem} (hm : Satisfies (frMem dd x R ra t (keyZ t W)) m) :
    ∃ c64 c72 : BitVec 64, Satisfies (LrTopKey.mem (keyA K dd x R ra t s c64 c72) (fp t) t.regs.r14.toBitVec t.regs.rsi.toBitVec W c64 c72) m := by
  have h : frMem dd x R ra t (keyZ t W) ⊢ ∃∗ c64 : BitVec 64, ∃∗ c72 : BitVec 64,
      LrTopKey.mem (keyA K dd x R ra t s c64 c72) (fp t) t.regs.r14.toBitVec t.regs.rsi.toBitVec W c64 c72 := by
    have e : ∀ Z, frMem dd x R ra t Z = Z ∗ frMem dd x R ra t emp := by
      intro Z
      unfold frMem
      rw [emp_sepConj]
      exact sepConj_left_comm _ _ _
    rw [e]
    unfold keyZ
    rw [sepConj_assoc, sepConj_assoc]
    refine entails_trans (sepConj_mono (ConLecheX86.F2.Prove.F11.Nest.Frame.memRegion_eight _) (sepConj_mono_left (ConLecheX86.F2.Prove.F11.Nest.Frame.memRegion_eight _))) ?_
    refine ex_elim fun c64 => ?_
    rw [sepConj_left_comm]
    refine ex_elim fun c72 => ?_
    refine Entails.sepExists_right c64 (Entails.sepExists_right c72 ?_)
    rw [← fr_keep K dd x R ra t s c64 c72 hok, e (_ ∗ _)]
    exact Entails.of_eq (by ac_rfl)
  obtain ⟨g, hh, hg⟩ := hm
  obtain ⟨c64, c72, h1⟩ := h g hh
  exact ⟨c64, c72, g, h1, hg⟩

end ConLecheX86.F2.Prove.Walk.LrTop
