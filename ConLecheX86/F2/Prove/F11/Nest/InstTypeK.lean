import ConLecheX86.F2.Prove.F11.Nest.InstTypeBase
import ConLecheX86.F2.Prove.F11.Nest.GrowGroupK
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.InstPisWithEnv
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.PiBinders
import ConLecheX86.F2.Prove.F11.G0.PiResult
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestInstType
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EnvFindI
import ConLecheX86.F2.Prove.F11.Nest.GroupCtors
import ConLecheX86.F2.Prove.F11.Nest.GroupCtorsLemmas
import ConLecheX86.F2.Prove.F11.Nest.GrowGroup
import ConLecheX86.F2.Prove.F11.Nest.GrowGroupKC
import ConLecheX86.F2.Prove.F11.Nest.GrowGroupLemmas
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.Nest.FrameSorts
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.InstType.Keep
open_if_ns ConLecheX86.Prove.F11.Nest.InstType.Keep
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest
open_if_ns ConLecheX86.Prove.F11.Nest.InstType

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt)
open ConLecheX86.F2.Prove.Env (EnvRep)

variable [XHost] (T : TierI)

def HeadRegsK (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T IT) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧
    s.regs.rbx.toBitVec = a.a.C ∧ s.regs.r12.toBitVec.toNat = a.a.hi ∧ s.regs.rbp.toBitVec = a.a.K ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (instTypeC T mode nd).args a s0 ∧ (instTypeC T mode nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    NcwOK a.a.C g.cw a.a.ctx a.a.holes ∧
    g.nw.toNat = g.bs.length ∧ (g.ty.setWidth 32).toNat = g.tyH ∧ LiveE g.σ.store g.tyH ∧
    g.sw.toNat = g.s ∧ (g.σ.store.decodeL g.s).isSome ∧ (g.σ.store.decodeL a.a.ctx.sort).isSome ∧
    ConLecheX86.F2.Prove.F7.KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ ConLecheX86.F2.Prove.F7.KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl ∧ g.bs.length < 2 ^ 62 ∧
    g.x.env = a.x.env

def cutsK (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T IT) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T) where
  lab | .entry => "ib_nest_inst_type" | .occ _ => "ib_nest_inst_type__occ" | .sort _ => "ib_nest_inst_type__sort"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (instTypeC T mode nd).args a s ∧ (instTypeC T mode nd).acc a s
    | .occ g => fun s => HeadRegsK T mode nd a t s g ∧ s.regs.r13.toBitVec.toNat = g.j ∧ OccOK T mode a g
    | .sort g => fun s => HeadRegsK T mode nd a t s g ∧ SortOK T mode a g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((instTypeC T mode nd).pre a t.noMem ∗ R))
    | .occ g => fun s => SepProp.Satisfies (HeadMem T a R ra t g s.regs.rsp.toBitVec
        (IbList g.lw (G0.cells32 g.bs) ∗ memRegion a.rt (g.lw.toNat - a.rt.toNat) ∗
          memRegion (g.lw + BitVec.ofNat 64 (4 * g.bs.length)) (g.rt.toNat - (g.lw.toNat + 4 * g.bs.length))))
    | .sort g => fun s => SepProp.Satisfies (HeadMem T a R ra t g s.regs.rsp.toBitVec
        (memRegion a.rt (g.rt.toNat - a.rt.toNat)))
  meas
    | .entry => fun _ => 2 ^ 65
    | .occ g => fun _ => g.bs.length - g.j + 1
    | .sort _ => fun _ => 0

/-! ## The regions -/

/-! ## The reads of the entry region -/

section Reads

omit T

/-- The access of `n` bytes at offset `(ea - a).toNat` of a word list. -/
theorem in_acc {a ea : BitVec 64} {l n : Nat} (h : WrOK a (8 * l)) (hb : (ea - a).toNat / 8 < l)
    (hn : (ea - a).toNat % 8 + n ≤ 8) : RdOK ea n :=
  (RdOK.of_wr h).within (by lia)

/-- `movl (%a,%i,8), r`: the access of word `i` of a word list. -/
theorem ix8_acc {a i : BitVec 64} {l : Nat} (h : WrOK a (8 * l)) (hi : i.toNat < l) (hi32 : i.toNat < 2 ^ 32) :
    RdOK (a + i * 8#64 + 0#64) 4 := by
  rw [BitVec.add_zero]
  refine (RdOK.of_wr h).within ?_
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

/-- The access of `n ≤ 4` bytes at unit `i + c / 4` of the arena, `c(%a,%i,4)`. -/
theorem unit_acc {a i : BitVec 64} {l c n : Nat} (h : RdOK a (4 * l)) (hi : i.toNat < 2 ^ 32)
    (hb : i.toNat + c / 4 < l) (hc : c % 4 = 0) (hc' : c < 2 ^ 32) (hn : n ≤ 4) :
    RdOK (a + i * 4#64 + BitVec.ofNat 64 c) n := by
  refine h.within ?_
  rw [show a + i * 4#64 + BitVec.ofNat 64 c - a = i * 4#64 + BitVec.ofNat 64 c by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]; lia

/-- `movl 4(%a), r` on a cell: its high half; the cell writable or read-only. -/
theorem half_rd {P F : SepProp} {a v : BitVec 64} (h : P ⊢ (a ↦₆₄ v) ∗ F) :
    MemRd (Satisfies P) (a + 4#64) .W32 ((v >>> (8 * 4)).setWidth 32) :=
  MemRd.of_pts64_in (off := 4) (w := .W32) h (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by decide)

theorem half_rdRO {P F : SepProp} {a v : BitVec 64} (h : P ⊢ (a ↦₆₄ᵣ v) ∗ F) :
    MemRd (Satisfies P) (a + 4#64) .W32 ((v >>> (8 * 4)).setWidth 32) :=
  MemRd.of_pts64RO_in (off := 4) (w := .W32) h (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by decide)

/-- One word of the KEY: read-only for `ro`, else owned. -/
def KeyW (ro : Bool) (a v : BitVec 64) : SepProp := if ro then a ↦₆₄ᵣ v else a ↦₆₄ v

/-- The KEY's list as its three words. -/
theorem keyW_cells (ro : Bool) (A k0 k1 k2 : BitVec 64) :
    (if ro then A ↦₆₄ᵣ* [k0, k1, k2] else A ↦₆₄* [k0, k1, k2]) =
      (KeyW ro A k0 ∗ KeyW ro (A + 8#64) k1 ∗ KeyW ro (A + 16#64) k2) := by
  have e : A + 8#64 + 8#64 = A + 16#64 := by rw [BitVec.add_assoc]; rfl
  cases ro <;> simp only [KeyW, Bool.false_eq_true, ↓reduceIte, pointsToWords64_cons, pointsToWords64RO_cons,
    pointsToWords64_nil, pointsToWords64RO_nil, sepConj_emp, e]

/-- A whole word of the KEY read. -/
theorem keyW_rd {P F : SepProp} {ro : Bool} {a v : BitVec 64} (h : P ⊢ KeyW ro a v ∗ F) : MemRd (Satisfies P) a .W64 v := by
  cases ro
  · exact MemRd.of_pts64 h
  · exact MemRd.of_pts64RO h

/-- The low half of a word of the KEY read. -/
theorem keyW_lo {P F : SepProp} {ro : Bool} {a v : BitVec 64} (h : P ⊢ KeyW ro a v ∗ F) :
    MemRd (Satisfies P) a .W32 (BitVec.setWidth 32 v) := by
  cases ro
  · exact MemRd.of_pts64_low (w := .W32) h
  · exact MemRd.of_pts64RO_low (w := .W32) h

/-- The high half of a word of the KEY read. -/
theorem keyW_hi {P F : SepProp} {ro : Bool} {a v : BitVec 64} (h : P ⊢ KeyW ro a v ∗ F) :
    MemRd (Satisfies P) (a + 4#64) .W32 ((v >>> (8 * 4)).setWidth 32) := by
  cases ro
  · exact half_rd h
  · exact half_rdRO h

/-- The KEY closed over its three words, under a frame. -/
theorem keyW_close {K : BitVec 64} {key : NestKey} {nPc : Nat} {k0 k1 k2 : BitVec 64} {ro : Bool} {P Q : SepProp}
    (hc : (lo32 [k0, k1, k2] 0).toNat = key.cname) (hv : (hi32 [k0, k1, k2] 0).toNat = key.lvls)
    (hd : (lo32 [k0, k1, k2] 2).toNat = key.ds.length) (hr : RdOK K 24) (hp : (hi32 [k0, k1, k2] 2).toNat = nPc)
    (h : P ⊢ ((KeyW ro K k0 ∗ KeyW ro (K + 8#64) k1 ∗ KeyW ro (K + 16#64) k2) ∗ HsRO k1 key.ds) ∗ Q) :
    P ⊢ KeyIn ro K key nPc ∗ Q := by
  cases ro
  · exact key_close_frame hc hv hd hr hp h
  · exact key_close_frame_ro hc hv hd hr hp h

end Reads

attribute [local xside] keyW_rd keyW_lo
attribute [local irreducible] KeyW

set_option maxHeartbeats 16000000 in
/-- The entry: the frame, `env_find`, `ib_family_telescope`, `ib_strip_pis_body`, `inst_lparams`,
`ib_inst_pis_with`, `ib_pi_binders`, the sort test, to the loop head with no binder done; both KEY cases (owned,
read-only) run the same text. -/
theorem r_entryK {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Nest.Code.IbNestInstType.code k) (mode : ConLeche.CheckMode)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (hty : TierTypes T) (nd dF dL dP dO dE : Nat)
    (hnd : 80 + max dF (max dL (max (dP + 48) (max dO dE))) ≤ nd)
    (hef : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L dF).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (hsb : (@ConLecheX86.F2.Prove.F11.G0.stripPisBodyC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L dL).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hip : (ConLecheX86.F2.Prove.F11.InstPis.ipwEC T dP).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders"))
    (a : IArgs T IT) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsK T mode nd a R ra t).Region ((instTypeKC T mode nd).Outcome 0 a R ra t) .entry := by
  have hk : XInfixAt ConLecheX86.F2.Prove.F11.Nest.Code.IbNestInstType.code_ib_nest_inst_type k := hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal16, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hhi, hdx, hnm, hls, hds, hsort⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  have hdxK := hdx
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h72 : a.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hfr, hfw⟩ := harea.guard (slack := 72) h72
  rw [show (instTypeC T mode nd).pre a t.noMem = ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
      IbRoom a.S a.rb a.rt a.rl ∗ (NctxFix a.a.C a.a.ctx a.a.holes ∗ KeyIn a.a.ro a.a.K a.a.key a.a.nPc) ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl, ← hsp,
    frame9e h72]
  refine wpS_conseq (P' := KeyIn a.a.ro a.a.K a.a.key a.a.nPc ∗ ?r1) (by xent) ?_
  rw [keyIn_eq, sepExists_sepConj_left]
  refine wpS_sepExists' fun kw => ?_
  rw [sepConj_assoc]
  refine wpS_pureL' fun hkw => ?_
  refine wpS_conseq (P' := NctxFix a.a.C a.a.ctx a.a.holes ∗ ?r2) (by xent) ?_
  rw [nctxFix_eq, sepExists_sepConj_left]
  refine wpS_sepExists' fun cw => ?_
  rw [sepConj_assoc]
  refine wpS_pureL' fun hcw => ?_
  obtain ⟨⟨hkl, hkc, hkv, hkd, hKr⟩, hkp⟩ := hkw
  obtain ⟨k0, k1, k2, rfl⟩ : ∃ k0 k1 k2, kw = [k0, k1, k2] := by
    match kw, hkl with | [k0, k1, k2], _ => exact ⟨k0, k1, k2, rfl⟩
  have hCr : RdOK a.a.C 88 := hcw.2.2.2.2.2.2.2.2.2.2.2.2
  rw [keyW_cells]
  focus
    rw [← hdx] at hKr; rw [← hdi] at hCr; rw [← hdx, ← hdi]
    xrun hk
    have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 72#64 - 8#64) := by
      have := harea.below (n := 80) (by lia)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 72#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hφ64 : a.φ < 2 ^ 64 := by unfold fuelTop at hφ; lia
    have hr72 : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; lia)]; rfl
    refine wpS_callEnvFindI T L (F := ?_) (by xtgt) hef a a.x a.σ a.φ a.rt emp a.a.key.cname ?_ h14 h15
      ?_ hnm hrep hφ64 hka harea8 (by rw [hr72]; lia) (by rw [hr72]; lia) hdf ?_ ?_
    case refine_2 =>
      simp only [IAt]
      xent
    case refine_3 =>
      show (BitVec.setWidth 64 (BitVec.setWidth 32 k0)).toNat = _
      rw [← hkc]
      simp [lo32, BitVec.toNat_setWidth]
      lia
    case refine_5 =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
      · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
      · repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
    case refine_4 =>
    intro s2 φ2 hφ2 hfa2 hdi2 _ _ _
    have h14' : s.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
    have h15' : s.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
    unfold FindAns at hfa2
    cases hfv : a.fe.findV a.σ.store a.a.key.cname with
    | none =>
      simp only [hfv] at hfa2
      obtain ⟨hax2, hdx2⟩ := hfa2
      xrun hk
      xend
      simp only [IAt] at hm
      exact Or.inr ⟨⟨GiveUp.exhausted, h14', h15', by first | rfl | exact hdf, hkept⟩, end_any' hm (by xent)⟩
    | some ciF2 =>
      simp only [hfv] at hfa2
      have hEr := L.ok _ _ _ _ hrep.2.2.1
      obtain ⟨pre, o, ⟨hax, hdx, hcr⟩, hlimw, hbg, hb0, hwb, Oth, hEC⟩ :=
        crec_in (S := a.S) hfa2 hEr (L.acc _ _ _ hka.2.2.1)
      have ho6 := hcr.1
      have hax' : s2.regs.rax.toBitVec = aB (L.img a.x.env) pre + BitVec.ofNat 64 (8 * o) := hax
      have hraxN : s2.regs.rax.toBitVec.toNat = (aB (L.img a.x.env) pre).toNat + 8 * o := by
        rw [hax', BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have i0d : (s2.regs.rax.toBitVec - aB (L.img a.x.env) pre).toNat / 8 = o := by
        rw [BitVec.toNat_sub, hraxN]; lia
      have i0m : (s2.regs.rax.toBitVec - aB (L.img a.x.env) pre).toNat % 8 = 0 := by
        rw [BitVec.toNat_sub, hraxN]; lia
      simp only [IAt, ConLecheX86.F2.Prove.F7.KCells, L.cells]
      rw [hEC]
      have hol : o + 1 < (aW (L.img a.x.env) pre).length := by lia
      have e0 : s2.regs.rax.toBitVec + 0#64 - aB (L.img a.x.env) pre = s2.regs.rax.toBitVec - aB (L.img a.x.env) pre := by
        rw [BitVec.add_zero]
      have hac0 : RdOK (s2.regs.rax.toBitVec + 0#64) 1 :=
        in_acc hwb (by rw [e0, i0d]; exact Nat.lt_of_succ_lt hol) (by rw [e0, i0m]; decide)
      xstep 2
      rotate_left 1
      refine wpS_cmp (RdM.mem AddrEq.base_disp
        (X86WP.Heap.MemRd.of_words64_in_low (a := aB (L.img a.x.env) pre) (ws := aW (L.img a.x.env) pre) (w := .W8)
          (ea := s2.regs.rax.toBitVec + 0#64) (by xent) (congrArg BitVec.toNat e0) i0m
          (by rw [i0d]; exact Nat.lt_of_succ_lt hol)) hac0) OpRdM.imm ?_
      xstep 4
      rotate_right 1
      ·
        exfalso
        have h0 : s2.regs.rax.toBitVec = 0#64 := by assumption
        have := congrArg BitVec.toNat h0
        rw [hraxN, BitVec.toNat_ofNat] at this
        lia
      ·
        xrun hk
        xend
        exact Or.inr ⟨⟨GiveUp.exhausted, h14', h15', by first | rfl | exact hdf, hkept⟩, end_any' hm (by xent)⟩
      · rename_i hb4
        have hk4 : ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD o 0) 0 8 = 4 := by
          rw [i0d] at hb4
          have := congrArg BitVec.toNat hb4
          rw [tag_byte] at this
          exact this
        obtain ⟨cvF2, capsF2, rfl⟩ := kind4 hcr hk4
        have i12d : (s2.regs.rax.toBitVec + 12#64 - aB (L.img a.x.env) pre).toNat / 8 = o + 1 := by
          rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN]; simp only [BitVec.toNat_ofNat]; lia
        have i12m : (s2.regs.rax.toBitVec + 12#64 - aB (L.img a.x.env) pre).toNat % 8 = 4 := by
          rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN]; simp only [BitVec.toNat_ofNat]; lia
        simp only [i12d, i12m]
        have hdx' : s2.regs.rdx.toBitVec = aB (L.img a.x.env) pre := hdx
        obtain ⟨-, -, hlps0, -, -⟩ := id hcr
        have hlps : ConLecheX86.Prove.Env.ListAt (aW (L.img a.x.env) pre) (aL (L.img a.x.env) pre)
            (ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD (o + 1) 0#64) 32 32) cvF2.lps := hlps0
        have hrcx : BitVec.setWidth 64 (BitVec.setWidth 32 ((aW (L.img a.x.env) pre).getD (o + 1) 0#64 >>> (8 * 4))) =
            BitVec.ofNat 64 (ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD (o + 1) 0#64) 32 32) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, ConLecheX86.Prove.Store.fld,
            Nat.shiftRight_eq_div_pow]
          all_goals lia
        rw [hrcx]
        generalize hpdef : ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD (o + 1) 0#64) 32 32 = p at hlps ⊢
        have hpn : p < 2 ^ 32 := by rw [← hpdef]; exact Nat.mod_lt _ (by decide)
        have hpl : p + 1 ≤ (aW (L.img a.x.env) pre).length := by
          have := hlps.1; unfold ConLecheX86.Prove.Env.listWords at this; lia
        have hpA : (s2.regs.rdx.toBitVec + BitVec.ofNat 64 p * 8#64 - aB (L.img a.x.env) pre).toNat = 8 * p := by
          rw [hdx']
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
          lia
        have iPd : (s2.regs.rdx.toBitVec + BitVec.ofNat 64 p * 8#64 - aB (L.img a.x.env) pre).toNat / 8 = p := by
          rw [hpA]; lia
        have iPm : (s2.regs.rdx.toBitVec + BitVec.ofNat 64 p * 8#64 - aB (L.img a.x.env) pre).toNat % 8 = 0 := by
          rw [hpA]; lia
        have iPd0 : (s2.regs.rdx.toBitVec + BitVec.ofNat 64 p * 8#64 + 0#64 - aB (L.img a.x.env) pre).toNat / 8 = p := by
          rw [BitVec.add_zero, hpA]; lia
        have iPm0 : (s2.regs.rdx.toBitVec + BitVec.ofNat 64 p * 8#64 + 0#64 - aB (L.img a.x.env) pre).toNat % 8 = 0 := by
          rw [BitVec.add_zero, hpA]; lia
        have hpn64 : (BitVec.ofNat 64 p).toNat < (aW (L.img a.x.env) pre).length := by
          rw [BitVec.toNat_ofNat]; lia
        rw [← hdx']
        rw [← hdx'] at hwb hbg
        generalize hvc : BitVec.ofNat 64 p = vc
        have hvcl : vc.toNat < (aW (L.img a.x.env) pre).length := by rw [← hvc]; exact hpn64
        have hvc32 : vc.toNat < 2 ^ 32 := by rw [← hvc, BitVec.toNat_ofNat]; lia
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
          (MemRd.of_words64_ix0_low (a := s2.regs.rdx.toBitVec) (idx := vc) (ws := aW (L.img a.x.env) pre) (w := .W32)
            (BitVec.add_zero _) rfl (by xent) hvcl) (ix8_acc hwb hvcl hvc32))) WrM.reg32 ?_
        xnorm
        have hcnt : ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD p 0#64) 0 32 = cvF2.lps.length := by
          have := hlps.2.1
          simpa [ConLecheX86.Prove.Env.u32At] using this
        obtain ⟨us, hus⟩ : ∃ us, a.σ.store.viewLs? a.a.key.lvls = some us := by
          unfold Store.lsLen? at hls
          cases h : a.σ.store.viewLs? a.a.key.lvls with
          | none => simp [h] at hls
          | some us => exact ⟨us, rfl⟩
        have hnode : a.σ.store.node? a.a.key.lvls = some (.ls us) := by
          unfold Store.viewLs? at hus
          split at hus
          · rename_i us' heq; cases hus; exact heq
          · cases hus
        have hwf : a.σ.store.WF := hrep.1.wf
        have har : ArenaOK2 a.σ.store a.x.img.us := hrep.1.arena
        have hwf2 : a.σ.store.WF2 := hrep.1.wf2
        have hli := ls_idx hwf2 har hnode
        obtain ⟨hlc, hl32⟩ := ls_cnt hwf2 har hnode
        have hlb := handle_bounds hwf hnode
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
          (keyW_hi (a := s.regs.rdx.toBitVec) (v := k0) (by xent)) (hKr.sub 4 4 (by decide)))) WrM.reg32 ?_
        xnorm
        have hva : BitVec.setWidth 64 (BitVec.setWidth 32 (k0 >>> (8 * 4))) = BitVec.ofNat 64 a.a.key.lvls := by
          apply BitVec.eq_of_toNat_eq
          rw [← hkv]
          simp [hi32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
          all_goals lia
        try rw [hva]
        simp only [StoreCells2]
        rw [← h15]
        have hBw : RdOK s.regs.r15.toBitVec (4 * a.x.img.us.length) := by rw [h15]; exact hka.1.2.1
        generalize hvl : BitVec.ofNat 64 a.a.key.lvls = vl
        have hvlN : vl.toNat = a.a.key.lvls := by
          rw [← hvl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
        have hvll : vl.toNat + 2 < a.x.img.us.length := by rw [hvlN]; exact Nat.lt_trans (Nat.lt_succ_self _) hli
        have hvl32 : vl.toNat < 2 ^ 32 := by rw [hvlN]; exact hlb.2
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
          (MemRd.of_words32_ix (a := s.regs.r15.toBitVec) (idx := vl) (vs := a.x.img.us) (c := 8)
            rfl rfl rfl (by decide) (by xent) hvll)
          (unit_acc hBw hvl32 hvll (by decide) (by decide) (by decide)))) WrM.reg32 ?_
        xnorm
        have hlc' : a.x.img.us.getD (a.a.key.lvls + 2) 0#32 = BitVec.ofNat 32 us.length := hlc
        have hraxv : BitVec.setWidth 64 (a.x.img.us.getD (vl.toNat + 2) 0#32) =
            BitVec.ofNat 64 us.length := by
          rw [hvlN, hlc']
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_setWidth]
          all_goals lia
        have hvcN : vc.toNat = p := by rw [← hvc, BitVec.toNat_ofNat]; lia
        have hrcxv : BitVec.setWidth 64 (BitVec.setWidth 32 ((aW (L.img a.x.env) pre).getD vc.toNat 0#64)) =
            BitVec.ofNat 64 cvF2.lps.length := by
          rw [hvcN]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, ← hcnt]
          simp [BitVec.toNat_setWidth, ConLecheX86.Prove.Store.fld]
          all_goals lia
        rw [hraxv, hrcxv]
        xrun hk
        ·
          xend
          exact Or.inr ⟨⟨GiveUp.reject, h14', h15', by first | rfl | exact hdf, hkept⟩, end_any' hm (by xent)⟩
        ·
          rename_i heq
          have hlen : us.length = cvF2.lps.length := by
            have h1 : BitVec.ofNat 64 us.length = BitVec.ofNat 64 cvF2.lps.length := by
              exact heq
            have h2 := congrArg BitVec.toNat h1
            have hc32 : cvF2.lps.length < 2 ^ 32 := by rw [← hcnt]; exact Nat.mod_lt _ (by decide)
            simp only [BitVec.toNat_ofNat] at h2
            lia
          have E := fun (_ : Unit) => (⟨hrcx, hpdef, hva, hvl, hdx'⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
          rw [h15, hdx', ← hEC, ← L.cells a.S a.B a.x.env]
          clear hraxv hrcxv heq hax hax' hdx hrcx hpdef hva hvl
          have hmF : dF ≤ max dF (max dL (max (dP + 48) (max dO dE))) := Nat.le_max_left _ _
          refine wpS_conseq (P' := Leaf.IbFrom a.S a.rb a.rl a.rt ∗ ?_)
            (SepProp.entails_trans (by xent) (sepConj_mono_left (ibFrom_intro hroom))) ?_
          refine ConLecheX86.F2.Prove.F11.Leaf.wpS_callKX T.V (F := ?_) (by xtgt) hft
            (⟨a.S, a.B, a.fe, a.x, a.σ, φ2, false, a.lo, a.lim, ⟨cvF2, capsF2, a.S, a.rb, a.rl, a.rt⟩⟩ :
              ConLecheX86.F2.Prove.F7.KArgs T.V Leaf.FTA)
            ?_ (by exact h14) (by exact h15) (hty a.fe a.x a.σ hrep _ _ hfv) ⟨rfl, rfl, by exact hfa2⟩ hrep
            (Nat.le_trans hφ2 hφ) (Nat.le_trans hφ2 hφ) hlim
            (by show a.lo.toNat + dF + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat; rw [hr72]; lia)
            hka hra harea8 (by show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; rw [hr72]; lia)
            (by first | rfl | exact hdf) ?_ ?_
          case refine_2 =>
            delta ConLecheX86.F2.Prove.F7.KAt Leaf.ftSig
            dsimp only
            simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
            xent
          case refine_4 =>
            intro ra' a' s' hg hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
            · rw [F7.callEntry_r14]; exact h14'
            · rw [F7.callEntry_r15]; exact h15'
            · repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
          case refine_3 =>
          intro s3 tyC σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          delta ConLecheX86.F2.Prove.F7.KAt Leaf.ftSig
          dsimp only
          obtain ⟨hty3, hlv3⟩ := hres3
          simp only [afterCall] at hty3
          have hwf3 : σ3.store.WF := hrep3.1.wf
          have hty32 : tyC < 2 ^ 32 := F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hlv3
          have hka3 : ConLecheX86.F2.Prove.F7.KAcc T.V a.S a.B x3 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo3
          have hr80 : (s.regs.rsp.toBitVec - 72#64 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 80 := by
            rw [BitVec.toNat_sub, hr72]; simp only [BitVec.toNat_ofNat]; lia
          refine wpS_exP (Entails.trans ?_ (ibFrom_open a.S a.rb a.rl a.rt ?_)) ?_
          · xent
          rintro top1 ⟨hroom1, hrt1⟩
          have hK16 : RdOK (s.regs.rdx.toBitVec + 16#64) 4 := hKr.sub 16 4 (by decide)
          xstep 2
          refine ConLecheX86.F2.Store.Given.wpS_rd (keyW_lo (a := s.regs.rdx.toBitVec + 16#64) (by xent)) (fun _ => ?_)
          xrun hk
          refine callHe0 (r := s.regs.rsp.toBitVec - 72#64) rfl (by xtgt) hsb
            (x := (⟨σ3, x3.img, top1⟩ : ConLecheX86.F2.Prove.F11.G0.BArgs RState)) (F := ?_) ?_ (by rw [hr72]; lia)
            (by first | rfl | exact hdf) ?_ ?_ ?_ ?_ ?_
          case refine_2 =>
            simp only [ConLecheX86.F2.Prove.F11.G0.stripPisBodyC, ConLecheX86.F2.Prove.F11.G0.stripBodyC, ConLecheX86.F2.Prove.F11.G0.BCells, ConLecheX86.F2.Prove.F11.G0.Arena, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, IbRoom,
              callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
            rw [memRegion_split_below (n := 8) (lo := a.lo) (r := s.regs.rsp.toBitVec - 72#64)
              (by rw [hr72]; lia)]
            xent
          case refine_3 =>
            simp only [ConLecheX86.F2.Prove.F11.G0.stripPisBodyC, ConLecheX86.F2.Prove.F11.G0.stripBodyC, ConLecheX86.F2.Prove.F11.G0.ArenaR, callEntry, MachineData.noMem, Reg64s.get64,
              Reg64s.set64, T.store_eq]
            refine ⟨⟨hrep3.1.wf2, hrep3.1.arena⟩, ?_⟩
            have key : ∀ n, n = tyC → (σ3.store.viewE? n).isSome = true := by
              intro n hn; rw [hn]; exact hlv3
            apply key
            exact zx_toNat hty3 hty32
          case refine_5 =>
            intro ra' a' s' hg _
            exact False.elim hg
          case refine_6 =>
            simp only [ConLecheX86.F2.Prove.F11.G0.stripPisBodyC, ConLecheX86.F2.Prove.F11.G0.stripBodyC, ConLecheX86.F2.Prove.F11.G0.ArenaAcc, callEntry, MachineData.noMem, Reg64s.get64,
              Reg64s.set64, h14, h15]
            exact ⟨hka3.1.2.1, RdOK.of_wr hra.2.1⟩
          case refine_7 =>
            exact harea8.guard (by rw [hr80]; lia)
          case refine_4 =>
          intro s5 hres5
          simp only [ConLecheX86.F2.Prove.F11.G0.stripPisBodyC, ConLecheX86.F2.Prove.F11.G0.stripBodyC, ConLecheX86.F2.Prove.F11.G0.BCells, ConLecheX86.F2.Prove.F11.G0.Arena, callEntry, MachineData.noMem,
            afterCall, Reg64s.get64, Reg64s.set64, T.store_eq] at hres5 ⊢
          obtain ⟨r5, hsp5, hrax5⟩ := hres5
          have hsp5' : (@stripPis RState T.I a.a.key.ds.length tyC) σ3 = .ok (r5, σ3) := by
            have e1 : (BitVec.setWidth 64 (BitVec.setWidth 32 k2)).toNat = a.a.key.ds.length := by
              rw [zx_toNat', ← hkd]; rfl
            rw [e1, zx_toNat hty3 hty32] at hsp5
            exact hsp5
          cases r5 with
          | none =>
            xstep 2
            · xend
              exact Or.inr ⟨⟨GiveUp.reject, h14', h15', by first | rfl | exact hdf, hkept⟩, end_any' hm (by xent)⟩
            · exfalso
              rename_i hnz
              have h0 : s5.regs.rax.toBitVec = 0#64 :=
                BitVec.eq_of_toNat_eq (by simpa [G0.bodyOr0] using hrax5)
              simp [h0] at hnz
          | some tb =>
          xstep 2
          ·
            xend
            exact Or.inr ⟨⟨GiveUp.reject, h14', h15', by first | rfl | exact hdf, hkept⟩, end_any' hm (by xent)⟩
          have henv3 : x3.env = a.x.env := hgeo3.2.2.1
          rw [L.cells a.S a.B x3.env, henv3, hEC]
          rw [hdx'] at hwb hbg
          clear hdx'
          have hac12 : RdOK (s2.regs.rax.toBitVec + 12#64) 4 :=
            in_acc hwb (by rw [i12d]; exact hol) (by rw [i12m]; decide)
          refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
            (X86WP.Heap.MemRd.of_words64_in_at (a := aB (L.img a.x.env) pre) (ws := aW (L.img a.x.env) pre) (w := .W32)
              (ea := s2.regs.rax.toBitVec + 12#64) (by xent) rfl (by rw [i12m]; decide) (by rw [i12d]; exact hol))
            hac12)) WrM.reg32 ?_
          xnorm
          try rw [(E ()).1, (E ()).2.1]
          xstep 2
          refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
            (keyW_hi (a := s.regs.rdx.toBitVec) (v := k0) (by xent)) (hKr.sub 4 4 (by decide)))) WrM.reg32 ?_
          xnorm
          try rw [(E ()).2.2.1, (E ()).2.2.2.1]
          have hwf3' : σ3.store.WF := hrep3.1.wf
          have har3 : ArenaOK2 σ3.store x3.img.us := hrep3.1.arena
          have hus3 : σ3.store.viewLs? a.a.key.lvls = some us := hext3.viewLs? hus
          have hnode3 : σ3.store.node? a.a.key.lvls = some (.ls us) := hext3.node? hnode
          have hwf3'' : σ3.store.WF2 := hrep3.1.wf2
          have hli3 := ls_idx hwf3'' har3 hnode3
          obtain ⟨hlc3, -⟩ := ls_cnt hwf3'' har3 hnode3
          have hB3 : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := by rw [h15]; exact hka3.1.2.1
          have hvll3 : vl.toNat + 2 < x3.img.us.length := by rw [hvlN]; exact Nat.lt_trans (Nat.lt_succ_self _) hli3
          xstep 1
          refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
            (MemRd.of_words32_ix (a := s.regs.r15.toBitVec) (idx := vl) (vs := x3.img.us) (c := 8)
              rfl rfl rfl (by decide) (by xent) hvll3)
            (unit_acc hB3 hvl32 hvll3 (by decide) (by decide) (by decide)))) WrM.reg32 ?_
          xnorm
          simp only [i12d, i12m]
          rw [(E ()).1, (E ()).2.1]
          xstep 1
          have hEC3 : T.V.envCells a.S a.B x3.env =
              aB (L.img a.x.env) pre ↦₆₄* aW (L.img a.x.env) pre ∗ Oth := by
            rw [L.cells, henv3, hEC]
          rw [← hEC3]
          have hmL : dL ≤ max dF (max dL (max (dP + 48) (max dO dE))) :=
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
          refine ConLecheX86.F2.Prove.F11.Leaf.wpS_callKX T.V (F := ?_) (by xtgt) hil
            (⟨a.S, a.B, a.fe, x3, σ3, φ3, false, a.lo, a.lim,
              ⟨cvF2.lps, a.a.key.lvls, us, tyC, .env (aB (L.img a.x.env) pre + BitVec.ofNat 64 (8 * p))⟩⟩ :
              ConLecheX86.F2.Prove.F7.KArgs T.V Leaf.ILA)
            ?_ (by exact h14) (by exact h15) ?_ ?_ hrep3
            (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ)) (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ)) hlim
            (by show a.lo.toNat + dL + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat; rw [hr72]; lia)
            hka3 (by first | trivial | exact ⟨⟩) harea8
            (by show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; rw [hr72]; lia)
            (by first | rfl | exact hdf) ?_ ?_
          case refine_2 =>
            delta ConLecheX86.F2.Prove.F7.KAt ConLecheX86.F2.Prove.F11.Leaf.ilpSig
            dsimp only
            simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, sepConj_emp, SepProp.emp_sepConj]
            rw [memRegion_split_below (n := 8) (lo := a.lo) (r := s.regs.rsp.toBitVec - 72#64)
              (by rw [hr72]; lia)]
            rw [show s.regs.rsp.toBitVec - 72#64 - 8#64 = s.regs.rsp.toBitVec - 80#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h15]
            xent
          case refine_3 =>
            simp only [ConLecheX86.F2.Prove.F11.Leaf.ilpSig, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, Leaf.KsLoc.addr]
            refine ⟨?_, ?_, hus3, ?_, ?_, hlv3⟩
            · rw [Nat.mul_comm 8 p, BitVec.ofNat_mul]
            · rw [← (E ()).2.2.2.1, BitVec.ofNat_add, Nat.mul_comm 4, BitVec.ofNat_mul, BitVec.add_assoc]
            · have hlc3' : x3.img.us.getD (a.a.key.lvls + 2) 0#32 = BitVec.ofNat 32 us.length := hlc3
              rw [hvlN]
              try simp only [BitVec.ushiftRight_zero]
              rw [hlc3', ← hlen, Nat.min_self]
              simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
              lia
            · exact zx_toNat hty3 hty32
          case refine_4 =>
            show Leaf.EnvListAt (L.img x3.env) _ cvF2.lps
            rw [henv3]
            cases pre
            · exact ⟨p, Or.inr ⟨rfl, hlps⟩⟩
            · exact ⟨p, Or.inl ⟨rfl, hlps⟩⟩
          case refine_6 =>
            intro ra' a' s' hg hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
            · rw [F7.callEntry_r14]; exact h14'
            · rw [F7.callEntry_r15]; exact h15'
            · repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
          case refine_5 =>
          intro s6 tl σ4 x4 φ4 hM4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
          delta ConLecheX86.F2.Prove.F7.KAt ConLecheX86.F2.Prove.F11.Leaf.ilpSig
          dsimp only
          obtain ⟨htl4, hlv4⟩ := hres4
          simp only [afterCall] at htl4
          have h6 : (@instLPFastF2 RState T.I coreWalkFuel cvF2.lps a.a.key.lvls tyC) σ3 = .ok (tl, σ4) := by
            rw [instLP_eq T coreWalkFuel cvF2.lps a.a.key.lvls tyC σ3 hus3]; exact hM4
          simp only [SepProp.emp_sepConj]
          have htl32 : tl < 2 ^ 32 := F2.Prove.F7.LiveE.lt32 hrep4.1.wf2 hlv4
          have hK8 : RdOK (s.regs.rdx.toBitVec + 8#64) 8 := hKr.sub 8 8 (by decide)
          xnorm
          refine ConLecheX86.F2.Store.Given.wpS_rd (keyW_rd (a := s.regs.rdx.toBitVec + 8#64) (by xent)) (fun _ => ?_)
          xstep 1
          refine ConLecheX86.F2.Store.Given.wpS_rd (keyW_lo (a := s.regs.rdx.toBitVec + 16#64) (by xent)) (fun _ => ?_)
          xstep 2
          have hka4 : ConLecheX86.F2.Prove.F7.KAcc T.V a.S a.B x4 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka3 hgeo4
          have hds4 : ∀ d ∈ a.a.key.ds, LiveE σ4.store d := fun d hd =>
            ConLecheX86.Prove.F7.LiveE.ext hext4 (ConLecheX86.Prove.F7.LiveE.ext hext3 (hds d hd))
          have hmP : dP + 48 ≤ max dF (max dL (max (dP + 48) (max dO dE))) :=
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          have hra1 : IbRoomAcc a.S top1 a.rl :=
            ⟨hra.1, hra.2.1, hra.2.2.1, hra.2.2.2.within (by
              have := hroom1.le2; have := hroom.le2; have := a.rt.isLt; have := top1.isLt
              simp only [BitVec.toNat_sub]; lia)⟩
          simp only [List.getD_cons_succ, List.getD_cons_zero]
          refine wpS_callIE T (F := ?_) (by xtgt) hip
            (⟨a.S, a.B, a.fe, x4, σ4, φ4, a.lo, a.lim, a.rb, top1, a.rl, ⟨k1, a.a.key.ds, tl⟩⟩ : IArgs T InstPis.IPA)
            ?_ (by exact h14) (by exact h15) ?_ (by trivial) hrep4
            (Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ))) hlim
            (by show a.lo.toNat + (dP + 48) + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat; rw [hr72]; lia)
            hroom1 hka4 hra1 (by first | trivial | exact ⟨⟩) harea8
            (by show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; rw [hr72]; lia)
            (by first | rfl | exact hdf) ?_ ?_
          case refine_2 =>
            simp only [IAt, InstPis.ipSig, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, IbRoom]
            rw [h14]
            xent
          case refine_3 =>
            simp only [InstPis.ipSig, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨?_, ?_, ?_, hlv4, hds4⟩
            · first | rfl | trivial
            · rw [zx_toNat', ← hkd]; rfl
            · exact zx_toNat htl4 htl32
          case refine_5 =>
            intro ra' a' s' hg hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
            · rw [F7.callEntry_r14]; exact h14'
            · rw [F7.callEntry_r15]; exact h15'
            · repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
          case refine_4 =>
          intro s7 v7 σ5 x5 φ5 rt5 hM5 hres5' hrep5 hgeo5 hka5 hext5 hφ5 hext5_pk hrt5 hroom5 henv5
          simp only [IAt, InstPis.ipSig]
          cases v7 with
          | none =>
            xrun hk
            · xend
              exact Or.inr ⟨⟨GiveUp.reject, h14', h15', by first | rfl | exact hdf, hkept⟩, end_any' hm (by xent)⟩
            · exfalso
              rename_i hnz
              have h0' : s7.regs.rax.toBitVec.toNat = 0 := hres5'
              have h0 : s7.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq h0'
              simp [h0] at hnz
          | some ty =>
          obtain ⟨hty7, hlv7⟩ := hres5'
          simp only [afterCall] at hty7
          xrun hk
          · xend
            exact Or.inr ⟨⟨GiveUp.reject, h14', h15', by first | rfl | exact hdf, hkept⟩, end_any' hm (by xent)⟩
          have hrt5' : top1.toNat ≤ rt5.toNat := hrt5
          have hroom5' : IbRoomOK a.rb rt5 a.rl := hroom5
          have hra5 : IbRoomAcc a.S rt5 a.rl :=
            ⟨hra.1, hra.2.1, hra.2.2.1, hra.2.2.2.within (by
              have := hroom5'.le2; have := hroom.le2; have := a.rt.isLt; have := rt5.isLt
              simp only [BitVec.toNat_sub]; lia)⟩
          refine callHe0 (r := s.regs.rsp.toBitVec - 72#64) rfl (by xtgt) hpb
            (x := (⟨σ5, x5.img, a.rb, rt5, a.rl⟩ : ConLecheX86.F2.Prove.F11.G0.LArgs RState)) (F := ?_) ?_ (by rw [hr72]; lia)
            (by first | rfl | exact hdf) ?_ ?_ ?_ ?_ ?_
          case refine_2 =>
            simp only [ConLecheX86.F2.Prove.F11.G0.piBindersC, ConLecheX86.F2.Prove.F11.G0.LCells, ConLecheX86.F2.Prove.F11.G0.Arena, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, IbRoom, callEntry,
              MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
            rw [memRegion_split_below (n := 8) (lo := a.lo) (r := s.regs.rsp.toBitVec - 72#64)
              (by rw [hr72]; lia)]
            xent
          case refine_3 =>
            simp only [ConLecheX86.F2.Prove.F11.G0.piBindersC, ConLecheX86.F2.Prove.F11.G0.ArenaR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
              T.store_eq]
            refine ⟨⟨hrep5.1.wf2, hrep5.1.arena⟩, ?_, hroom5'⟩
            have key : ∀ n, n = ty → (σ5.store.viewE? n).isSome = true := by
              intro n hn; rw [hn]; exact hlv7
            apply key
            exact hty7
          case refine_5 =>
            intro ra' a' s' hg hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
            · rw [F7.callEntry_r14]; exact h14'
            · rw [F7.callEntry_r15]; exact h15'
            · repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
          case refine_6 =>
            simp only [ConLecheX86.F2.Prove.F11.G0.piBindersC, ConLecheX86.F2.Prove.F11.G0.ArenaAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
              h14, h15]
            exact ⟨hka5.1.2.1, hra5⟩
          case refine_7 =>
            exact harea8.guard (by rw [hr80]; lia)
          case refine_4 =>
          intro s8 hres8
          simp only [ConLecheX86.F2.Prove.F11.G0.piBindersC, callEntry, MachineData.noMem, afterCall, Reg64s.get64, Reg64s.set64,
            T.store_eq] at hres8 ⊢
          obtain ⟨bs, r8, hpb8, hrax8, hrdx8, hrcx8⟩ := hres8
          rw [hty7] at hpb8
          refine wpS_conseq (P' := (∃∗ bs' : List Handle, ∃∗ r' : Handle,
              ⌜(@piBinders RState T.I coreWalkFuel s7.regs.rax.toBitVec.toNat) σ5 = .ok ((bs', r'), σ5)⌝ ∗
                (ConLecheX86.F2.Prove.F11.G0.Arena s.regs.r15.toBitVec x5.img ∗ G0.IbOut s.regs.r14.toBitVec a.rb rt5 a.rl bs')) ∗ ?_)
            (by xent) ?_
          rw [sepExists_sepConj_left]
          refine wpS_sepExists' fun bs' => ?_
          rw [sepExists_sepConj_left]
          refine wpS_sepExists' fun r' => ?_
          rw [sepConj_assoc]
          refine wpS_pureL' fun hpb8' => ?_
          rw [hty7] at hpb8'
          obtain ⟨h1, -⟩ := Prod.mk.inj (Except.ok.inj (hpb8.symm.trans hpb8'))
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          have hty32' : ty < 2 ^ 32 := F2.Prove.F7.LiveE.lt32 hrep5.1.wf2 hlv7
          have hbinders : (∀ b ∈ bs, LiveE σ5.store b ∧ b < 2 ^ 32) ∧ LiveE σ5.store r8 ∧ r8 < 2 ^ 32 := by
            have h := @InstTypeBinders.piBinders_live RState T.I σ5 (by rw [T.store_eq]; exact hrep5.1.wf) ty
              (by rw [T.store_eq]; exact hlv7) hty32' bs r8 hpb8
            rw [T.store_eq] at h
            exact h
          simp only [G0.IbOut, ConLecheX86.F2.Prove.F11.G0.Arena]
          refine wpS_conseq
            (P' := ⌜G0.IbRoomGrow a.rb rt5 (round8 (4 * bs.length)) a.rl⌝ ∗ ?_) (by xent) ?_
          refine wpS_pureL' fun hroom8 => ?_
          refine wpS_conseq (by
            exact keyW_close hkc hkv hkd hKr hkp (by xent)) ?_
          refine wpS_conseq (P' := HsRO (cw.getD 1 0#64) a.a.ctx.names ∗ ?_) (by simp only [NRest]; xent) ?_
          rw [hsro_eq (cw.getD 1 0#64) a.a.ctx.names, sepExists_sepConj_left]
          refine wpS_sepExists' fun nv => ?_
          rw [sepConj_assoc]
          refine wpS_pureL' fun hnv => ?_
          obtain ⟨hnv1, hnv2⟩ := hnv
          have hn32 : ∀ h ∈ a.a.ctx.names, h < 2 ^ 32 := by
            rw [← hnv1]; intro h hh; obtain ⟨v, -, rfl⟩ := List.mem_map.mp hh; exact v.isLt
          have hnr : RdOK (cw.getD 1 0#64) (4 * a.a.ctx.names.length) := by
            rw [← hnv1, List.length_map]; exact hnv2
          refine wpS_conseq (hsro_close_frame hnv1 hnv2 (by xent)) ?_
          obtain ⟨v8, hv8⟩ := Option.isSome_iff_exists.mp hbinders.2.1
          have hsp8 := F2.Prove.F7.viewE_span hrep5.1 hv8
          have hB5 : RdOK s.regs.r15.toBitVec (4 * x5.img.us.length) := by rw [h15]; exact hka5.1.2.1
          have hr8l : s8.regs.rax.toBitVec.toNat < x5.img.us.length := by rw [hrax8]; exact (it_span3 hsp8).1
          have hr8l1 : s8.regs.rax.toBitVec.toNat + 2 < x5.img.us.length := by
            rw [hrax8]; exact (it_span3 hsp8).2
          have hr832 : s8.regs.rax.toBitVec.toNat < 2 ^ 32 := by rw [hrax8]; exact hbinders.2.2
          refine wpS_cmp (RdM.mem AddrEq.base_idx_disp
            (MemRd.of_words32_ix0_lowU (a := s.regs.r15.toBitVec) (idx := s8.regs.rax.toBitVec) (us := x5.img.us) (w := .W8)
              (BitVec.add_zero _) rfl (by xent) (by decide) hr8l)
            (unit_acc (c := 0) hB5 hr832 hr8l (by decide) (by decide) (by decide))) OpRdM.imm ?_
          xstep 1
          rotate_left 1
          refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
            (MemRd.of_words32_ix (a := s.regs.r15.toBitVec) (idx := s8.regs.rax.toBitVec) (vs := x5.img.us) (c := 8)
              rfl rfl rfl (by decide) (by xent) hr8l1)
            (unit_acc hB5 hr832 hr8l1 (by decide) (by decide) (by decide)))) WrM.reg32 ?_
          rotate_right 1
          xrun hk
          ·
            xend
            exact Or.inr ⟨⟨GiveUp.reject, h14', h15', by first | rfl | exact hdf, hkept⟩, end_any' hm (by xent)⟩
          have htag : BitVec.setWidth 8 (x5.img.us.getD s8.regs.rax.toBitVec.toNat 0#32) = 3#8 := by assumption
          rw [hrax8] at htag
          have hsort8 : ∃ u, v8 = .sort u := by
            have htn := F2.Prove.F7.viewE_tag8 hrep5.1 hv8
            rw [show BitVec.setWidth 8 (x5.img.us.getD _ 0) = 3#8 from htag] at htn
            cases v8
            all_goals first
              | exact ⟨_, rfl⟩
              | exact absurd htn (Nat.ne_of_beq_eq_false rfl)
          obtain ⟨u8, rfl⟩ := hsort8
          obtain ⟨hdu8, -, hu8⟩ := F2.Prove.F7.viewE_sort hrep5.1 hv8
          have hext35 : a.σ.store.Ext σ5.store := (hext3.trans hext4).trans hext5
          have hext35_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext3.trans hext4) hext5 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 hext4 hext3_pk hext4_pk) hext5_pk)
          have hgeo35 : IGeom T a.x x5 :=
            ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo4)) hgeo5
          have hφ35 : φ5 ≤ a.φ := Nat.le_trans hφ5 (Nat.le_trans hφ4 (Nat.le_trans hφ3 hφ2))
          have henv35 : x5.env = a.x.env :=
            (show x5.env = x4.env from henv5).trans (hgeo4.2.2.1.trans henv3)
          obtain ⟨vS, hvS⟩ := Option.isSome_iff_exists.mp hsort
          have hdS : (σ5.store.decodeL a.a.ctx.sort).isSome :=
            ConLecheX86.Link.decodeL_isSome_of_view hrep5.1.wf (hext35.viewL? hvS)
          have hgrow : rt5.toNat + round8 (4 * bs.length) ≤ a.rl.toNat := hroom8.nowrap
          have hrt8 : (rt5 + BitVec.ofNat 64 (round8 (4 * bs.length))).toNat = rt5.toNat + round8 (4 * bs.length) := by
            have := a.rl.isLt
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := round8 (4 * bs.length)) (by lia)]
            exact Nat.mod_eq_of_lt (by lia)
          xcut (.occ ⟨σ5, x5, φ5, rt5 + BitVec.ofNat 64 (round8 (4 * bs.length)), cw, aB (L.img a.x.env) pre,
            s7.regs.rax.toBitVec,
            BitVec.setWidth 64 (x5.img.us.getD (s8.regs.rax.toBitVec.toNat + 2) 0#32),
            s8.regs.rdx.toBitVec, s8.regs.rcx.toBitVec, bs, 0, u8, ty⟩)
          · refine ⟨⟨?_, hdi, ?_, hdxK, h14', h15', by first | rfl | exact hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩,
              by rw [← hsp]; exact hal16, hcw, hrcx8, ?_, hlv7, ?_, hdu8, hdS, hrep5, hgeo35, hka5, hext35, hφ35, hext35_pk,
              ?_, hroom8.toIbRoomOK, ?_, henv35⟩, by first | rfl | trivial, ?_⟩
            · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 + 72#64
              rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            · exact hsi
            · rw [← h14']; exact h14
            · rw [← h15']; exact h15
            · show (BitVec.setWidth 32 s7.regs.rax.toBitVec).toNat = ty
              rw [BitVec.toNat_setWidth, hty7]; exact Nat.mod_eq_of_lt hty32'
            · show (BitVec.setWidth 64 (x5.img.us.getD (s8.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = u8
              rw [hrax8]; exact unit_low32 hu8
            · show a.rt.toNat ≤ (rt5 + BitVec.ofNat 64 (round8 (4 * bs.length))).toNat
              rw [hrt8]; lia
            ·
              show bs.length < 2 ^ 62
              have : 4 * bs.length ≤ round8 (4 * bs.length) := by unfold round8; lia
              have := a.rl.isLt
              lia
            ·
              refine ⟨Nat.zero_le _, ?_, ?_, hbinders.1, hn32, hnr, ?_⟩
              · show a.rt.toNat ≤ s8.regs.rdx.toBitVec.toNat
                rw [hrdx8]; lia
              · show s8.regs.rdx.toBitVec.toNat + 4 * bs.length ≤
                  (rt5 + BitVec.ofNat 64 (round8 (4 * bs.length))).toNat
                rw [hrdx8, hrt8]
                have : 4 * bs.length ≤ round8 (4 * bs.length) := by unfold round8; lia
                lia
              · intro σ' hlv hany
                rw [List.drop_zero] at hany
                have hm1 : (@EnvV.find? RState T.I a.fe a.a.key.cname) a.σ = .ok (some (.indInfo cvF2 capsF2), a.σ) := by
                  rw [find_eq, hfv]
                have hm2 : (@viewLsLen RState T.I a.a.key.lvls) a.σ = .ok (some us.length, a.σ) := by
                  rw [lsLen_eq]; unfold Store.lsLen?; rw [hus]; rfl
                have hm9 : (@view RState T.I r8) σ5 = .ok (.sort u8, σ5) := view_eq T r8 σ5 hv8
                exact model_entry T mode a.fe a.a.ctx a.a.hi a.a.key hm1 hm2 hlen hM3 hsp5' h6 hM5 hpb8 hm9 σ' hlv hany
          · simp only [HeadMem, NRest]
            obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8', u9⟩ := rsp_up s.regs.rsp.toBitVec
            rw [← hdxK, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, hrdx8,
              memRegion_split_below (n := 8) (lo := a.lo) (r := s.regs.rsp.toBitVec - 72#64) (by rw [hr72]; lia),
              ← region_join (a := a.rt) (b := top1) (c := rt5) hrt1 hrt5', hrt8, Nat.add_sub_add_left,
              u0, u1, u2, u3, u4, u5, u6, u7, u8', u9]
            rw [hrdx8, h14, h15, hdi] at hm
            simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
            xsep hm
          · show bs.length - 0 + 1 < 2 ^ 65
            have := s8.regs.rcx.toBitVec.isLt
            lia

theorem r_occK {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Nest.Code.IbNestInstType.code k) (mode : ConLeche.CheckMode) (nd : Nat)
    (dO : Nat) (hnd : 80 + dO ≤ nd)
    (hno : (nestOccROK T dO).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (a : IArgs T IT) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsK T mode nd a R ra t).Region ((instTypeKC T mode nd).Outcome 0 a R ra t) (.occ g) := by
  have hk : XInfixAt ConLecheX86.F2.Prove.F11.Nest.Code.IbNestInstType.code_ib_nest_inst_type k := hk
  xenter hk
  obtain ⟨⟨htsp, hrbx, h12, hrbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hcw, hnw, hty,
    hlty, hsw, hds, hdc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, hb62, henv⟩, hj, hocc⟩ := hpre
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hfr, hfw⟩ := harea.guard (slack := 72) (by lia)
  rw [hts] at hfr hfw
  simp only [HeadMem]
  xstep 3
  ·
    rename_i hge
    have hge' : (s.regs.r13.toBitVec.ult g.nw) = false := by assumption
    have hjn : g.j = g.bs.length := by
      have h1 := hocc.1
      have h2 : ¬ (s.regs.r13.toBitVec.toNat < g.nw.toNat) := by simpa [BitVec.ult] using hge'
      lia
    xcut (.sort g)
    · refine ⟨⟨htsp, hrbx, h12, hrbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hcw, hnw, hty,
        hlty, hsw, hds, hdc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, hb62, henv⟩, ?_⟩
      intro σ' h
      exact hocc.2.2.2.2.2.2 σ' h (by rw [hjn, List.drop_length]; rfl)
    · refine Satisfies.mono (HeadMem_mono T a R ra t g _
        (room_join (vs := G0.cells32 g.bs) hocc.2.1 (by simp only [G0.cells32, List.length_map]; exact hocc.2.2.1))) ?_
      simp only [HeadMem, G0.cells32, List.length_map]
      simp only [G0.cells32, List.length_map] at hm
      xsep hm
    · show 0 < g.bs.length - g.j + 1; lia
  ·
    rename_i hlt
    have hlt' : (s.regs.r13.toBitVec.ult g.nw) = true := by assumption
    have hjl : g.j < g.bs.length := by
      have : s.regs.r13.toBitVec.toNat < g.nw.toNat := by simpa [BitVec.ult] using hlt'
      lia
    have hjv : s.regs.r13.toBitVec.toNat < (G0.cells32 g.bs).length := by simp only [G0.cells32, List.length_map]; lia
    have hb4 : 4 * (G0.cells32 g.bs).length < 2 ^ 64 := by
      simp only [G0.cells32, List.length_map]; have := g.rt.isLt; have := hocc.2.2.1; lia
    have hCr : RdOK s.regs.rbx.toBitVec 88 := by rw [hrbx]; exact hcw.2.2.2.2.2.2.2.2.2.2.2.2
    have hea : (g.lw + s.regs.r13.toBitVec * 4#64).toNat = g.lw.toNat + 4 * g.j := by
      have h1 := g.rt.isLt; have h2 := hocc.2.2.1
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hj]
      lia
    have hLr : RdOK (g.lw + s.regs.r13.toBitVec * 4#64) 4 := by
      refine RdOK.within_wr hra.2.2.2 ?_
      have h1 := hocc.2.1; have h2 := hocc.2.2.1; have h3 := hroom.le2
      have hle : a.rt ≤ g.lw + s.regs.r13.toBitVec * 4#64 := by rw [BitVec.le_def, hea]; lia
      rw [BitVec.toNat_sub_of_le hle, hea]
      lia
    rw [ibList_cellB _ _ _ hjv hb4, cw_at01 _ _ hcw.1, ← hrbx]
    have hC4 : RdOK (s.regs.rbx.toBitVec + 4#64) 4 := hCr.sub 4 4 (by decide)
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_rd (half_rdRO (a := s.regs.rbx.toBitVec) (by xent)) (fun _ => ?_)
    xrun hk
    obtain ⟨hjle, hrtlw, hlwrt, hbl, hn32, hnr, hmod⟩ := hocc
    have hbj := hbl _ (List.getElem_mem hjl)
    have hhs : IbList.hs (a.a.ctx.names.map (BitVec.ofNat 32)) = a.a.ctx.names := hs_cells hn32
    have hcj : (G0.cells32 g.bs).getD s.regs.r13.toBitVec.toNat 0#32 = BitVec.ofNat 32 g.bs[g.j] := by
      rw [hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp only [G0.cells32, List.length_map]; lia)]
      simp [G0.cells32]
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 80) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    xcallK hno with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
        ⟨g.cw.getD 1 0#64, a.a.ctx.names.map (BitVec.ofNat 32), a.a.ctx.nP, a.a.hi, g.bs[g.j]⟩⟩ :
        ConLecheX86.F2.Prove.F7.KArgs T.V NestOccRArgs) (frame := F)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, hhs, NRest]
      xent
    case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
    case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
    case hregs =>
      refine ⟨rfl, ?_, ?_, ?_, ?_, hbj.1, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 0 0#64))).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), List.length_map]
        exact hcw.2.1
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 0 0#64 >>> 32))).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        exact hcw.2.2.1
      · show s.regs.r12.toBitVec.toNat = _; exact h12
      · show (BitVec.setWidth 64 ((G0.cells32 g.bs).getD s.regs.r13.toBitVec.toNat 0#32)).toNat = _
        rw [hcj, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbj.2]
        exact Nat.mod_eq_of_lt (Nat.lt_trans hbj.2 (by decide))
      ·
        show (a.a.ctx.names.map (BitVec.ofNat 32)).length < 2 ^ 60
        rw [List.length_map, ← hcw.2.1]
        exact Nat.lt_trans (BitVec.isLt _) (by decide)
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + dO + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka
    case hxacc => show RdOK _ (4 * (a.a.ctx.names.map (BitVec.ofNat 32)).length); rw [List.length_map]; exact hnr
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
    case hret =>
      intro s1 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt, hhs]
      have hwf : g.σ.store.WF := hrep.1.wf
      have hrun := @nestOcc_run RState T.I g.σ (by rw [T.store_eq]; exact hwf) a.a.ctx.names a.a.ctx.nP a.a.hi
        g.bs[g.j] (by rw [T.store_eq]; exact hbj.1) hbj.2
      have hM1' : (@nestOcc RState T.I a.a.ctx.names a.a.ctx.nP a.a.hi g.bs[g.j]) g.σ = .ok (v, σ1) := by
        have := hM1; simp only [hhs] at this; exact this
      rw [show (@nestOcc RState T.I a.a.ctx.names a.a.ctx.nP a.a.hi g.bs[g.j]) g.σ =
        (@nestOcc RState T.I a.a.ctx.names a.a.ctx.nP a.a.hi g.bs[g.j]).run g.σ from rfl, hrun] at hM1'
      obtain ⟨hv, hσ⟩ := Prod.mk.inj (Except.ok.inj hM1')
      subst hσ
      xrun hk
      ·
        xend
        exact Or.inr ⟨⟨GiveUp.reject, h14, h15, by first | rfl | exact hdf, hkept⟩, end_any' hm (by xent)⟩
      ·
        rename_i hz
        have hz' : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
        have hvf : v = false := by
          have h2 : s1.regs.rax.toBitVec.toNat = v.toNat := hres1
          cases v with
          | false => rfl
          | true =>
            exfalso
            have h3 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = 0 := by rw [hz']; rfl
            rw [BitVec.toNat_setWidth, h2] at h3
            simp at h3
        subst hvf
        have hf : (@nestOcc RState T.I a.a.ctx.names a.a.ctx.nP a.a.hi g.bs[g.j]) g.σ = .ok (false, g.σ) := by
          rw [show (@nestOcc RState T.I a.a.ctx.names a.a.ctx.nP a.a.hi g.bs[g.j]) g.σ =
            (@nestOcc RState T.I a.a.ctx.names a.a.ctx.nP a.a.hi g.bs[g.j]).run g.σ from rfl, hrun, ← hv]
        xcut (.occ ⟨g.σ, x1, φ1, g.rt, g.cw, g.base, g.ty, g.sw, g.lw, g.nw, g.bs, g.j + 1, g.s, g.tyH⟩)
        · refine ⟨⟨htsp, hrbx, h12, hrbp, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
            hal, hcw, hnw, hty, hlty, hsw, hds, hdc, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1),
            hka.of_geom hgeo1, hext, Nat.le_trans hφ1 hφ,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk, hrt, hroom, hb62, hgeo1.2.2.1.trans henv⟩, ?_,
            ⟨by show g.j + 1 ≤ g.bs.length; lia, hrtlw, hlwrt, hbl, hn32, hnr, ?_⟩⟩
          · show (s.regs.r13.toBitVec + 1#64).toNat = g.j + 1
            have := g.rt.isLt
            rw [BitVec.toNat_add, hj, BitVec.toNat_ofNat]
            lia
          · intro σ' hlv hany
            refine hmod σ' hlv ?_
            rw [List.drop_eq_getElem_cons hjl,
              anyM_cons_false (f := fun b => @nestOcc RState T.I a.a.ctx.names a.a.ctx.nP a.a.hi b) hf]
            exact hany
        · simp only [HeadMem, NRest]
          rw [hrbx, ← cw_at01 _ _ hcw.1, ← ibList_cellB _ _ _ hjv hb4] at hm
          xsep hm
        · show g.bs.length - (g.j + 1) + 1 < g.bs.length - g.j + 1; lia

theorem r_sortK {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Nest.Code.IbNestInstType.code k) (mode : ConLeche.CheckMode) (nd dE : Nat)
    (hnd : 80 + dE ≤ nd)
    (hle : (lvlEquivK T dE).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (a : IArgs T IT) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsK T mode nd a R ra t).Region ((instTypeKC T mode nd).Outcome 0 a R ra t) (.sort g) := by
  have hk : XInfixAt ConLecheX86.F2.Prove.F11.Nest.Code.IbNestInstType.code_ib_nest_inst_type k := hk
  xenter hk
  obtain ⟨⟨htsp, hrbx, h12, hrbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hcw, hnw, hty,
    hlty, hsw, hds, hdc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, hb62, henv⟩, hsok⟩ := hpre
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hfr, hfw⟩ := harea.guard (slack := 72) (by lia)
  rw [hts] at hfr hfw
  have hCr : RdOK s.regs.rbx.toBitVec 88 := by rw [hrbx]; exact hcw.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [HeadMem]
  rw [← hrbx, cw_at7 _ _ hcw.1]
  xrun hk
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  xcallK hle with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨g.s, a.a.ctx.sort⟩⟩ : ConLecheX86.F2.Prove.F7.KArgs T.V LuArgs)
    (frame := F)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xent
  case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
  case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
  case hregs =>
    refine ⟨?_, ?_, hds, hdc⟩
    · show g.sw.toNat = g.s; exact hsw
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 7 0#64))).toNat = a.a.ctx.sort
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact hcw.2.2.2.2.2.2.2.2.1
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + dE + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
  case hret =>
    intro s1 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xrun hk
    ·
      xend
      exact Or.inr ⟨⟨GiveUp.decline, h14, h15, by first | rfl | exact hdf, hkept⟩, end_any' hm (by xent)⟩
    ·
      xend
      exact Or.inr ⟨⟨GiveUp.reject, h14, h15, by first | rfl | exact hdf, hkept⟩, end_any' hm (by xent)⟩
    ·
      rename_i h1
      xend
      have hob : ob3K v = 1 := by
        have h2 := hres1
        simp only [resOB3K] at h2
        rw [← h2]
        show (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = 1
        rw [h1]; rfl
      have hv : v = some true := by
        rcases v with _ | _ | _
        · simp [ob3K] at hob
        · simp [ob3K] at hob
        · rfl
      subst hv
      have hM1' : (@lvlEq? RState T.I g.s a.a.ctx.sort) g.σ = .ok (some true, σ1) := hM1
      have hext' : a.σ.store.Ext σ1.store :=
        ⟨fun h e he => hext1.nodes h e (hext.nodes h e he), Nat.le_trans hext.top hext1.top,
          hext1.cap.trans hext.cap, hext1.ctx.trans hext.ctx⟩
      refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T (g.bs.length, g.tyH) σ1 x1 φ1 g.rt ?_ (by first | rfl | exact hdf)
        ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
        ⟨hsok σ1 hM1', ⟨hnw, hb62, hty, hlty.ext hext1⟩, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1),
          hka.of_geom hgeo1, hext', Nat.le_trans hφ1 hφ,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk, hrt, hroom⟩ (by exact hgeo1.2.2.1.trans henv) ?_
      · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
        rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B x1 ∗ KnotWords a.S a.lim φ1 false ∗
          IbRoom a.S a.rb g.rt a.rl ∗ (NctxFix a.a.C a.a.ctx a.a.holes ∗ KeyIn a.a.ro a.a.K a.a.key a.a.nPc) ∗
          memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)
        rw [htsp, frame9 (lo := a.lo) (r := s.regs.rsp.toBitVec) (by rw [← htsp]; lia), nctxFix_eq]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc, sepConj_pure_left_comm]
        refine Satisfies.mono (Entails.sepExists_right g.cw (pure_intro hcw)) ?_
        rw [hrbx, ← cw_at7' _ _ hcw.1] at hm
        have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right cells_to_mr))) hm
        xsep hm'

/-- **`ib_nest_inst_type` meets `instTypeKC`** (the env image kept) at every placement of its code. -/
theorem it_meets_codeK {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Nest.Code.IbNestInstType.code k) (mode : ConLeche.CheckMode)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (hty : TierTypes T) (nd dF dL dP dO dE : Nat)
    (hnd : 80 + max dF (max dL (max (dP + 48) (max dO dE))) ≤ nd)
    (hef : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L dF).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (hsb : (@ConLecheX86.F2.Prove.F11.G0.stripPisBodyC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L dL).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hip : (ConLecheX86.F2.Prove.F11.InstPis.ipwEC T dP).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders"))
    (hno : (nestOccROK T dO).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hle : (lvlEquivK T dE).Meets 0 (Kraken.Labels.label! "lvl_equiv")) :
    (instTypeKC T mode nd).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type") := by
  have hndE : 80 + dE ≤ nd := by lia
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsK T mode nd x R ra t).runs_label
    (fun | .entry => r_entryK T hk mode L hty nd dF dL dP dO dE hnd hef hft hsb hil hip hpb x R ra t
         | .occ g => r_occK T hk mode nd dO (by lia) hno x R ra t g
         | .sort g => r_sortK T hk mode nd dE hndE hle x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

theorem ib_nest_inst_type_meetsK {k : Nat} (_hk : XInfixAt ConLecheX86.F2.Prove.F11.Nest.Code.IbNestInstType.code k) (T : TierI)
    (mode : ConLeche.CheckMode) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd dF dL dP dO dE : Nat)
    (_hnd : 80 + max dF (max dL (max (dP + 48) (max dO dE))) ≤ nd) (_hty : TierTypes T)
    (_hef : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (_hft : (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L dF).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (_hsb : (@ConLecheX86.F2.Prove.F11.G0.stripPisBodyC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (_hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L dL).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (_hip : (ConLecheX86.F2.Prove.F11.InstPis.ipwEC T dP).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (_hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders"))
    (_hno : (nestOccROK T dO).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (_hle : (lvlEquivK T dE).Meets 0 (Kraken.Labels.label! "lvl_equiv")) :
    (instTypeKC T mode nd).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type") :=
  it_meets_codeK T _hk mode L _hty nd dF dL dP dO dE _hnd _hef _hft _hsb _hil _hip _hpb _hno _hle

end ConLecheX86.F2.Prove.F11.Nest.InstType.Keep
