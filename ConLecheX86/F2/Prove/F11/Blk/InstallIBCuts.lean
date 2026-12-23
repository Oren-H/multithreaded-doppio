import ConLecheX86.Prove.F11.Blk.InstallIBCode
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.Prove.F11.Blk.InstallIBCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.IIns

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Blk

/-! ## The model's prefixes -/

/-! ## The ghost of a cut inside the function -/

structure Mid (T : TierI) where
  σ : RState
  x : KImg T.V
  φ : Nat
  cs : List CInfoH
  tbs : List (Option ProjTableH)
  dws : List (BitVec 64)
  rws : List (BitVec 64)
  wrs : WR

variable [XHost] (T : TierI)

/-- The room's top at a mid cut: past the DL words and the lists above them. -/
def midRt (dl : BitVec 64) (m : Mid T) : BitVec 64 :=
  dl + BitVec.ofNat 64 (8 * m.dws.length + 8 * m.rws.length)

def midWR (a : IArgs T InA) (_dl : BitVec 64) (m : Mid T) : WR := m.wrs ++ [(a.a.q, a.a.qws)]

def MidFire (a : IArgs T InA) (dl : BitVec 64) (m : Mid T) : Prop :=
  ∃ fvs : List RecRuleFireH, fvs.length = m.cs.length ∧
    (∀ j (hj : j < m.cs.length) (hj' : j < fvs.length),
      FireE a.a.b a.a.R (midWR T a dl m) (dlDesc m.dws j) fvs[j] m.cs[j]) ∧
    ∀ fv ∈ fvs, ConLecheX86.Prove.F7.FireLive m.σ.store fv

def MidOK (a : IArgs T InA) (CR : T.V.Env → BitVec 64 → CInfoH → Prop) (dl : BitVec 64) (m : Mid T) : Prop :=
  m.dws.length = 1 + 8 * (a.a.p.k + a.a.p.numCtors + a.a.p.recs.length) ∧
    (m.dws.getD 0 0#64).toNat = a.a.p.k + a.a.p.numCtors + a.a.p.recs.length ∧
    m.tbs.length = a.a.p.members.length ∧ a.a.ts = m.tbs.filterMap id ∧
    (∀ i (hi : i < m.tbs.length), Tbl.TQEntry a.a.p a.a.q a.a.qws i m.tbs[i]) ∧
    m.cs.length ≤ a.a.p.k + a.a.p.numCtors + a.a.p.recs.length ∧
    KRep T.V (EnvV.pushAll m.cs a.fe) m.x m.σ ∧ IGeom T a.x m.x ∧ KAcc T.V a.S a.B m.x ∧
    a.σ.store.Ext m.σ.store ∧ m.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store m.σ.store a.x.img m.x.img ∧
    dl = a.rt ∧
    (midRt T dl m).toNat = dl.toNat + 8 * m.dws.length + 8 * m.rws.length ∧
    a.rt.toNat ≤ (midRt T dl m).toNat ∧ IbRoomOK a.rb (midRt T dl m) a.rl ∧
    (∃ recs : List (BitVec 64), recs.length = m.cs.length ∧
      ∀ j (h1 : j < recs.length) (h2 : j < m.cs.length), CR m.x.env recs[j] m.cs[j]) ∧
    WRLay (dl + BitVec.ofNat 64 (8 * m.dws.length)) m.wrs m.rws ∧
    (∀ j (hj : j < m.cs.length) (hj' : j < (ConLecheX86.Prove.F11.Blk.IIns.dlTbs m.tbs m.cs.length).length),
      DescAtE a.a.b a.a.R (midWR T a dl m) (dlDesc m.dws j) (ConLecheX86.Prove.F11.Blk.IIns.dlTbs m.tbs m.cs.length)[j] m.cs[j]) ∧
    MidFire T a dl m

/-- The bound the band change of the measure needs, from the SHAPE header's u32 fields. -/
def MidBnd (a : IArgs T InA) : Prop := ConLecheX86.Prove.F11.Blk.IIns.remSteps a.a.p.members + a.a.p.recs.length < 2 ^ 40

theorem MidOK.dl_out {a : IArgs T InA} {CR : T.V.Env → BitVec 64 → CInfoH → Prop} {dl : BitVec 64} {m : Mid T}
    (h : MidOK T a CR dl m)
    (hfull : m.cs.length = a.a.p.k + a.a.p.numCtors + a.a.p.recs.length) :
    ∃ fvs, (∃ tbs, a.a.ts = tbs.filterMap id ∧ DLAt a.a.b a.a.R (midWR T a dl m) m.cs tbs fvs m.dws) ∧
      ∀ fv ∈ fvs, ConLecheX86.Prove.F7.FireLive m.σ.store fv := by
  obtain ⟨hd0, hd1, hlen, hts, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdesc, fvs, hfl, hfe, hlive⟩ := h
  have hk : m.tbs.length ≤ m.cs.length := by
    rw [hlen, hfull]; simp [BlockShape.k]; omega
  refine ⟨fvs, ⟨ConLecheX86.Prove.F11.Blk.IIns.dlTbs m.tbs m.cs.length, ?_, ?_, ?_, ?_, ?_, hfl, hfe⟩, hlive⟩
  · rw [ConLecheX86.Prove.F11.Blk.IIns.dlTbs_filterMap _ _ hk]; exact hts
  · rw [hd0, hfull]
  · rw [hd1, hfull]
  · exact ConLecheX86.Prove.F11.Blk.IIns.dlTbs_length _ _
  · intro j hj hj'; exact hdesc j hj (by simpa using hj)

/-! ## The outcomes of `installIC` (form (A): its post is `ibXC`'s with `∃∗ fvs` and `FireLive`) -/

/-- **The return** of `ib_install` (`ibXC.out_ret` with the fires: their list `fvs`, live in the store left). -/
theorem installIC.out_ret {CR : T.V.Env → BitVec 64 → CInfoH → Prop} {FA : RO → BitVec 64 → BlockShape → Prop}
    {nd : Nat} {a : IArgs T InA} {F : SepProp} {ra : Int64} {t st : MachineData}
    (v : List CInfoH) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64) (fvs : List RecRuleFireH)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : ((do
            let cs ← @blockConstantsF2 RState T.I a.a.p
            @bumpLGenN RState T.I cs.length
            pure cs) : AM RState (List CInfoH)) a.σ = .ok (v, σ') ∧ (inSig FA nd).res v σ' st.noMem ∧
      KRep T.V ((inSig FA nd).view a.a a.fe v) x' σ' ∧
      IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧
      IbRoomOK a.rb rt' a.rl)
    (hx : ∃ recs : List (BitVec 64), recs.length = v.length ∧
      ∀ j (h1 : j < recs.length) (h2 : j < v.length), CR x'.env recs[j] v[j])
    (hfl : ∀ fv ∈ fvs, ConLecheX86.Prove.F7.FireLive σ'.store fv)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ (inSig FA nd).xcells a.a ∗
        inOutF a.a v fvs st.noMem a.rt rt' ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ F)) :
    (installIC T CR FA nd).Outcome 0 a F ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
    (Entails.sepExists_right φ' (Entails.sepExists_right rt' (Entails.sepExists_right fvs
      (SepProp.pure_intro ⟨hres, hx, hfl⟩))))))

/-- The give-ups of `installIC` are `ibC`'s (the same `ends`; `ibXC.out_end_of` at the new post). -/
theorem installIC.out_end_of {CR : T.V.Env → BitVec 64 → CInfoH → Prop} {FA : RO → BitVec 64 → BlockShape → Prop}
    {nd : Nat} {a : IArgs T InA} {F : SepProp} {ra : Int64} {t t' st : MachineData} {pc : Int64}
    (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) :
    (installIC T CR FA nd).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans h h14 h15 hk, hm⟩

/-! ## The frame -/

/-- **The memory at a mid cut**, written relative to the cut's own `rsp` (`sp`): the saved words, the five slots
`sl` (`[rsp]` isRec, `[rsp+8]` DL, `[rsp+16]` the count, `[rsp+24]` the CS entry, `[rsp+32]` the pad), the call
slot, the reduction state's cells at the cut's image, the room above the records, the argument records, the DL
record with the lists above it, the stack area still free, and the frame. -/
def MidMem (a : IArgs T InA) (F : SepProp) (ra : Int64) (t : MachineData) (sp : BitVec 64)
    (sl : List (BitVec 64)) (dl : BitVec 64) (m : Mid T) : SepProp :=
  ConLecheX86.Prove.F11.Blk.IIns.Saved ra t sp ∗ (sp ↦₆₄* sl) ∗ memRegion (sp - 8#64) 8 ∗
    (KCells T.V a.S a.B m.x ∗ KnotWords a.S a.lim m.φ false ∗ IbRoom a.S a.rb (midRt T dl m) a.rl ∗
      (ROCells a.a.R ∗ a.a.b.cells ∗ (a.a.q ↦₆₄* a.a.qws)) ∗
      ((dl ↦₆₄* m.dws) ∗ ((dl + BitVec.ofNat 64 (8 * m.dws.length)) ↦₆₄* m.rws)) ∗
      memRegion a.lo ((sp - 8#64).toNat - a.lo.toNat) ∗ F)

def MidRegs (a : IArgs T InA) (CR : T.V.Env → BitVec 64 → CInfoH → Prop)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧ s.regs.rbx.toBitVec = a.a.pa ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧ s.df = false ∧ Kept t s ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (installIC T CR FA nd).args a s0 ∧
      (installIC T CR FA nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

/-! ## The cuts -/

/-- The five cuts: the entry and the heads of the four loops, each with its ghost values.

* `ind dl isRec i m` — the formers' loop at member `i`: `r12 = dl + 8 + 64 i`, `r13 = i`.
* `mem dl isRec mi m` — the members' loop at member `mi`: `rbp` its MS entry, `r13 = p.k - mi`.
* `ctor dl isRec mi ci m` — the constructors' loop at member `mi`'s constructor `ci`: `[rsp+24]` its CS entry,
  `[rsp+16] = ctorsOf p mi - ci`.
* `recC dl isRec r m` — the recursors' loop at recursor `r`: `r13` its RS entry, `[rsp+16] = p.recs.length - r`.
-/
inductive Cut (T : TierI) where
  | entry
  | ind (dl : BitVec 64) (isRec : Bool) (i : Nat) (m : Mid T)
  | mem (dl : BitVec 64) (isRec : Bool) (mi : Nat) (m : Mid T)
  | ctor (dl : BitVec 64) (isRec : Bool) (mi ci : Nat) (m : Mid T)
  | recC (dl : BitVec 64) (isRec : Bool) (r : Nat) (m : Mid T)

variable (CR : T.V.Env → BitVec 64 → CInfoH → Prop) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
  (a : IArgs T InA) (F : SepProp) (ra : Int64) (t : MachineData)

def cuts2 : Cuts (Cut T) where
  lab
    | .entry => "ib_install"
    | .ind .. => "ib_install__ind"
    | .mem .. => "ib_install__mem"
    | .ctor .. => "ib_install__ctor"
    | .recC .. => "ib_install__rec"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (installIC T CR FA nd).args a s ∧ (installIC T CR FA nd).acc a s
    | .ind dl isRec i m => fun s => MidRegs T a CR FA nd t s ∧ MidOK T a CR dl m ∧ MidBnd T a ∧
        s.regs.rbp.toBitVec = a.a.q ∧ s.regs.r13.toBitVec.toNat = i ∧
        s.regs.r12.toBitVec = dl + BitVec.ofNat 64 (8 + 64 * i) ∧ i ≤ a.a.p.k ∧
        m.cs.length = i ∧ (∃ σ0 σf, @blockIsRec RState T.I a.a.p a.σ = .ok (isRec, σ0) ∧
          @ConLecheX86.Prove.F11.Blk.IIns.formersTake RState T.I a.a.p isRec i σ0 = .ok (m.cs, σf) ∧
          m.σ = Nat.repeat (@IndCtx.bumpGen RState T.I) m.cs.length σf)
    | .mem dl isRec mi m => fun s => MidRegs T a CR FA nd t s ∧ MidOK T a CR dl m ∧ MidBnd T a ∧
        s.regs.r13.toBitVec.toNat = a.a.p.k - mi ∧ mi ≤ a.a.p.k ∧
        s.regs.r12.toBitVec = dl + BitVec.ofNat 64 (8 + 64 * m.cs.length) ∧
        (∃ hdr, ShapeAt a.a.R a.a.b a.a.pa a.a.p (fun h => h = hdr) ∧
          s.regs.rbp.toBitVec = MsAddr hdr mi ∧ ShNC a.a.p hdr ∧ ShNR a.a.p hdr) ∧
        (∃ fs σ0 σf, @blockIsRec RState T.I a.a.p a.σ = .ok (isRec, σ0) ∧
          @ConLecheX86.Prove.F11.Blk.IIns.formersTake RState T.I a.a.p isRec a.a.p.k σ0 = .ok (fs, σf) ∧
          m.cs = fs ++ ConLecheX86.Prove.F11.Blk.IIns.ctorsTake a.a.p mi ∧ m.σ = Nat.repeat (@IndCtx.bumpGen RState T.I) m.cs.length σf)
    | .ctor dl isRec mi ci m => fun s => MidRegs T a CR FA nd t s ∧ MidOK T a CR dl m ∧ MidBnd T a ∧
        s.regs.r13.toBitVec.toNat = a.a.p.k - mi ∧ mi < a.a.p.k ∧ ci ≤ ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi ∧
        s.regs.r12.toBitVec = dl + BitVec.ofNat 64 (8 + 64 * m.cs.length) ∧
        (∃ hdr, ShapeAt a.a.R a.a.b a.a.pa a.a.p (fun h => h = hdr) ∧
          s.regs.rbp.toBitVec = MsAddr hdr mi ∧ ShNC a.a.p hdr ∧ ShNR a.a.p hdr) ∧
        (∃ fs σ0 σf, @blockIsRec RState T.I a.a.p a.σ = .ok (isRec, σ0) ∧
          @ConLecheX86.Prove.F11.Blk.IIns.formersTake RState T.I a.a.p isRec a.a.p.k σ0 = .ok (fs, σf) ∧
          m.cs = fs ++ ConLecheX86.Prove.F11.Blk.IIns.ctorsTake a.a.p mi ++ ConLecheX86.Prove.F11.Blk.IIns.groupTake a.a.p mi ci ∧ m.σ = Nat.repeat (@IndCtx.bumpGen RState T.I) m.cs.length σf)
    | .recC dl isRec r m => fun s => MidRegs T a CR FA nd t s ∧ MidOK T a CR dl m ∧ MidBnd T a ∧
        r ≤ a.a.p.recs.length ∧
        s.regs.r12.toBitVec = dl + BitVec.ofNat 64 (8 + 64 * m.cs.length) ∧
        (∃ hdr, ShapeAt a.a.R a.a.b a.a.pa a.a.p (fun h => h = hdr) ∧
          s.regs.r13.toBitVec = shRecs hdr + BitVec.ofNat 64 (48 * r) ∧
          ShNC a.a.p hdr ∧ ShNR a.a.p hdr) ∧
        (∃ fs rs σ0 σ1 σf, @blockIsRec RState T.I a.a.p a.σ = .ok (isRec, σ0) ∧
          @ConLecheX86.Prove.F11.Blk.IIns.formersTake RState T.I a.a.p isRec a.a.p.k σ0 = .ok (fs, σ1) ∧
          @blockRecsF2 RState T.I a.a.p (a.a.p.recs.take r) σ1 = .ok (rs, σf) ∧
          m.cs = fs ++ ConLecheX86.Prove.F11.Blk.IIns.ctorsTake a.a.p a.a.p.k ++ rs ∧ m.σ = Nat.repeat (@IndCtx.bumpGen RState T.I) m.cs.length σf)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((installIC T CR FA nd).pre a t.noMem ∗ F))
    | .ind dl isRec _ m => fun s => SepProp.Satisfies (∃∗ c0 : BitVec 64, ∃∗ c1 : BitVec 64, ∃∗ c2 : BitVec 64,
        MidMem T a F ra t s.regs.rsp.toBitVec (ConLecheX86.Prove.F11.Blk.IIns.slotsInd isRec dl c0 c1 c2) dl m)
    | .mem dl isRec _ m => fun s => SepProp.Satisfies (∃∗ c0 : BitVec 64, ∃∗ c1 : BitVec 64, ∃∗ c2 : BitVec 64,
        MidMem T a F ra t s.regs.rsp.toBitVec (ConLecheX86.Prove.F11.Blk.IIns.slotsInd isRec dl c0 c1 c2) dl m)
    | .ctor dl isRec mi ci m => fun s => SepProp.Satisfies (∃∗ c2 : BitVec 64,
        ∃∗ hdr : List (BitVec 64), ∃∗ e : List (BitVec 64),
        ⌜ShapeAt a.a.R a.a.b a.a.pa a.a.p (fun h => h = hdr) ∧ InRO a.a.R (MsAddr hdr mi) e ∧ e.length = 5⌝ ∗
        MidMem T a F ra t s.regs.rsp.toBitVec
          (ConLecheX86.Prove.F11.Blk.IIns.slotsInd isRec dl (BitVec.ofNat 64 (ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi - ci))
            (CsAddr hdr e ci) c2) dl m)
    | .recC dl isRec r m => fun s => SepProp.Satisfies (∃∗ c1 : BitVec 64, ∃∗ c2 : BitVec 64,
        MidMem T a F ra t s.regs.rsp.toBitVec
          (ConLecheX86.Prove.F11.Blk.IIns.slotsInd isRec dl (BitVec.ofNat 64 (a.a.p.recs.length - r)) c1 c2) dl m)
  meas
    | .entry => fun _ => 2 ^ 200
    | .ind _ _ i _ => fun _ => 2 ^ 150 + (a.a.p.k - i)
    | .mem _ _ mi _ => fun _ => 2 ^ 100 + 2 * ConLecheX86.Prove.F11.Blk.IIns.remSteps (a.a.p.members.drop mi)
    | .ctor _ _ mi ci _ => fun _ =>
        2 ^ 100 + 2 * (ConLecheX86.Prove.F11.Blk.IIns.remSteps (a.a.p.members.drop (mi + 1)) + (ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi - ci)) + 1
    | .recC _ _ r _ => fun _ => 2 ^ 80 + (a.a.p.recs.length - r)

end ConLecheX86.F2.Prove.F11.Blk.IIns
