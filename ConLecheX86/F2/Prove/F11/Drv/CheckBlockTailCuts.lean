import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.F2.Prove.F11.Drv.TailModel
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCode
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.Drv.PassRecG
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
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
import ConLecheX86.F2.Model2.Copy2

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlockTail

open_if_ns ConLecheX86.F2.Prove.F11.Drv

/-- The generated family's entries. -/
abbrev GE := CValH × TargetMajor × List Handle

variable [XHost]

/-- The witnesses of `PassRec R b block pp q r1 r2`: the seven PASS words'
contents, the pass's new chunks (64-bit `Rn`, u32 `Rn32`: DgenSpec v4), the table's NFS cell addresses, `SH_LVLS` of
the new SHAPE, the environment's image `E` the RD's outside classes point into (DgenSpec v6, PassRec's last
witness). -/
structure PW where
  p1 : BitVec 64
  rd : BitVec 64
  prm : BitVec 64
  L : BitVec 64
  ntbl : BitVec 64
  kflat : BitVec 64
  C : BitVec 64
  Rn : RO
  Rn32 : Dgen.RO32
  as : List (BitVec 64)
  lv : Handle
  E : ConLecheX86.Prove.Env.EnvImg
  J : SepProp

def PW.facts (R : RO) (b : Blk) (block : List CInfoH) (pp : BitVec 64) (q : BlockPass) (r1 r2 : BitVec 64)
    (Ex : ConLecheX86.Prove.Env.EnvImg) (w : PW) : Prop :=
  RdOK pp 56 ∧ InSpan r1 r2 pp 56 ∧ ROAcc w.Rn ∧ Dgen.ROAcc32 w.Rn32 ∧
    ShapeRd (w.Rn ++ R) b w.p1 q.p ∧ BlockFlagsCheck.RdMsIn (w.Rn ++ R) w.rd q.cls ∧
    PassGen (w.Rn ++ R) w.Rn32 b w.E w.p1 q w.lv block w.rd w.prm w.L w.ntbl w.as ∧
    w.kflat = (if nestKindsFlat q.kinds then 1#64 else 0#64) ∧ Nest.EnvPfxKeep w.E Ex

/-- The cells of `PassRec` at the witnesses `w` but the new chunks `ROCells w.Rn` (which the cuts hold together with
the caller's, `ROCells (w.Rn ++ R)`, the callees' `xcells`): the PASS words, the pass's u32 chunks (lent to
`ib_gen_rec_check` as its `R32`), the rest. -/
def PW.rest (pp : BitVec 64) (_q : BlockPass) (w : PW) : SepProp :=
  (pp ↦₆₄* [w.p1, w.rd, w.prm, w.L, w.ntbl, w.kflat, w.C]) ∗ Dgen.ROCells32 w.Rn32 ∗ w.J

/-! ## The ghosts of the cuts -/

variable (T : TierI)

structure GN where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

structure GR where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  fe2b : EnvV
  gs : List GE
  o : BitVec 64
  gs' : List GE
  Rx : RO
  J : SepProp

inductive Cut (T : TierI) | entry | nofl (g : GN T) | recs (g : GR T)

/-- The model's pass record at the call's view (`tailIC`'s model runs `checkBlockTail` at it). -/
abbrev qv (a : IArgs T TailA) : BlockPass := { a.a.q with env1 := a.fe }

abbrev feB (g : GR T) (p : BlockShape) : EnvV := (consBlockRecsBareTemp p 0 g.gs g.fe2b []).1

/-- The ghost of the `ib_gen_rec_check` call from the PASS witnesses alone: the SHAPE `p1` in
the chunks `Rn ++ R`, the pass's parameters, table, RD and classes, the block, the four argument words from PASS
(`rdx` PASS+16, `rcx` PASS+24, `r8` PASS+32, `r9` PASS+8), the table's NFS addresses, `SH_LVLS` `lv` (mode and
`nested` placeholders: `GenIn` reads neither). -/
def genY0 (R : RO) (b : Blk) (q : BlockPass) (block : List CInfoH) (w : PW) (lv : Handle) : Dgen.GenA :=
  { mode := .verified, R := w.Rn ++ R, R32 := w.Rn32, b := b, pa := w.p1, p := q.p, nested := false,
    params := q.params, tbl := q.tbl, rd := q.rd, ms := q.cls, block := block,
    wP := w.prm, wT := w.L, wN := w.ntbl, wR := w.rd, as := w.as, lv := lv, E := w.E }

/-- The ghost of the `ib_gen_rec_check` call: `genY0` at the tail's mode, `nested` from `ib_block_nested_bit`. -/
def genY (w : PW) (a : IArgs T TailA) (nested : Bool) : Dgen.GenA :=
  { genY0 a.a.R a.a.b a.a.q a.a.block w w.lv with mode := a.a.mode, nested := nested }

/-- What the `ib_gen_rec_check` call reads of the PASS (`GenIn`; `PassGen` of `PW.facts`, `genFacts_of`). -/
def GenFacts (w : PW) (a : IArgs T TailA) : Prop := Dgen.GenIn (genY T w a false)

/-- A span inside the readable span `[r1, r2)` is readable. -/
theorem InSpan.rdOK {r1 r2 a : BitVec 64} {n : Nat} (hs : InSpan r1 r2 a n) (h : RdOK r1 (r2.toNat - r1.toNat)) :
    RdOK a n :=
  h.within (by obtain ⟨h1, h2⟩ := hs; have := a.isLt; have := r1.isLt; rw [BitVec.toNat_sub]; omega)

/-- BLOCK's fill within its words and BLOCK inside the address space. -/
def BlkOK (b : Blk) : Prop := b.top ≤ b.bw.length ∧ b.bb.toNat + 8 * b.bw.length < 2 ^ 64

abbrev tailXC (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (PR : ConLecheX86.Prove.Env.EnvImg → Store → PassViewB) (PL : PassLive)
    (QV : TablesView) (BK : BlockRel) (nd : Nat) : Contract (IArgs T TailA) :=
  tailIC T L PR PL QV BK nd

/-- `GenFacts` from `PW.facts` (`PassGen` is `GenIn` at the PASS's fields but BLOCK's two facts) and `BlkOK`. -/
theorem genFacts_of {w : PW} {a : IArgs T TailA}
    (h : PW.facts a.a.R a.a.b a.a.block a.a.pp a.a.q a.a.r1 a.a.r2 a.a.Ex w) (hb : BlkOK a.a.b) :
    GenFacts T w a := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩ := h.2.2.2.2.2.2.1
  exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, hb.1, hb.2, g14, g15⟩

/-- A list of name handles each of which decodes decodes as a list (`Store.decNs` is `mapM decodeN`). -/
theorem tail_decNs_of_liveNm {st : Store} :
    ∀ {hs : List Handle}, (∀ n ∈ hs, Leaf.LiveNm st n) → (st.decNs hs).isSome
  | [], _ => by simp [Store.decNs]
  | a :: as, h => by
    have h1 : (st.decodeN a).isSome := h a (by simp)
    have h2 : (st.decNs as).isSome := tail_decNs_of_liveNm (fun n hn => h n (by simp [hn]))
    obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨As, hAs⟩ := Option.isSome_iff_exists.1 h2
    simp only [Store.decNs] at hAs
    simp [Store.decNs, List.mapM_cons, hA, hAs]

/-- **A recursor's level parameters decode** when its common data is live (`G2.CVLiveN`, `Dgen.GenRes`' first
part): the fact `RecsArgs.regs` asks of every generated recursor. -/
theorem tail_decNs_of_cvLiveN {st : Store} {cv : CValH} (h : G2.CVLiveN st cv) :
    (st.decNs cv.levelParams).isSome :=
  tail_decNs_of_liveNm h.2.2

theorem tail_lookupOK_of_envOKW {fe : EnvV} {st : Store} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (h : EnvOKW fe st img e) : G2.LookupOK st fe :=
  ⟨h.names, h.types, h.tctors, h.lives, h.tbodies, h.decs⟩

/-! ## Unpacking and packing the PASS record (for the composition and the return) -/

theorem tail_roAcc_append : ∀ {A B : RO}, ROAcc A → ROAcc B → ROAcc (A ++ B)
  | [], _, _, hB => hB
  | _ :: _, _, ⟨h1, h2⟩, hB => ⟨h1, tail_roAcc_append h2 hB⟩

theorem tail_inRO_rd {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hR : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hR.1.sub _ _ (by omega)
    · exact ih hR.2 ⟨c', hc', o, rfl, hl, hr⟩

def Unpacks (PR : ConLecheX86.Prove.Env.EnvImg → Store → PassViewB) : Prop :=
  ∀ (Ex : ConLecheX86.Prove.Env.EnvImg) (st : Store) (R : RO) (b : Blk) (block : List CInfoH) (pp : BitVec 64)
    (q : BlockPass) (r1 r2 : BitVec 64), RdOK r1 (r2.toNat - r1.toNat) →
    PR Ex st R b block pp q r1 r2 ⊢
      ∃∗ w : PW, ⌜PW.facts R b block pp q r1 r2 Ex w ∧ G4T.ParamLvlsAt st q.p.lps w.lv ∧
        ((ROCells w.Rn ∗ PW.rest pp q w) ⊢ PR Ex st R b block pp q r1 r2)⌝ ∗ (ROCells w.Rn ∗ PW.rest pp q w)

/-- **`PassRecG FA` unpacks**: the same witnesses, with `FA` as the pure part of the untouched rest
`w.J`, beside the two room spans. -/
theorem PassRecG.unpacks (FA : FlagsView) : Unpacks (PassRecG FA) := by
  intro Ex st R b block pp q r1 r2 hrd
  unfold PassRecG
  refine Entails.sepExists_elim fun p1 => Entails.sepExists_elim fun rd => Entails.sepExists_elim fun prm =>
    Entails.sepExists_elim fun L => Entails.sepExists_elim fun ntbl => Entails.sepExists_elim fun kflat =>
    Entails.sepExists_elim fun C => Entails.sepExists_elim fun Rn => Entails.sepExists_elim fun Rn32 =>
    Entails.sepExists_elim fun as => Entails.sepExists_elim fun lv => Entails.sepExists_elim fun E => ?_
  refine pure_elim fun ⟨h1, h2, h2', h3, hfa, h5, h6, h7, h8, h9⟩ => ?_
  let J : SepProp := ⌜FA (Rn ++ R) p1 q.p⌝ ∗
    RoomBytes r1 (pp.toNat - r1.toNat) ∗ RoomBytes (pp + 56#64) (r2.toNat - (pp.toNat + 56))
  refine Entails.sepExists_right ⟨p1, rd, prm, L, ntbl, kflat, C, Rn, Rn32, as, lv, E, J⟩ ?_
  have hF : PW.facts R b block pp q r1 r2 Ex ⟨p1, rd, prm, L, ntbl, kflat, C, Rn, Rn32, as, lv, E, J⟩ :=
    ⟨InSpan.rdOK h1 hrd, h1, h2, h2', h3, h5, h6, h7, h8⟩
  have hP : (ROCells (⟨p1, rd, prm, L, ntbl, kflat, C, Rn, Rn32, as, lv, E, J⟩ : PW).Rn ∗
      PW.rest pp q ⟨p1, rd, prm, L, ntbl, kflat, C, Rn, Rn32, as, lv, E, J⟩) ⊢
      PassRecG FA Ex st R b block pp q r1 r2 := by
    unfold PassRecG
    refine Entails.sepExists_right p1 <| Entails.sepExists_right rd <| Entails.sepExists_right prm <|
      Entails.sepExists_right L <| Entails.sepExists_right ntbl <| Entails.sepExists_right kflat <|
      Entails.sepExists_right C <| Entails.sepExists_right Rn <| Entails.sepExists_right Rn32 <|
      Entails.sepExists_right as <| Entails.sepExists_right lv <| Entails.sepExists_right E ?_
    simp only [PW.rest, J]
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
    refine pure_elim fun hfa' => ?_
    refine SepProp.entails_trans ?_ (pure_intro ⟨h1, h2, h2', h3, hfa', h5, h6, h7, h8, h9⟩)
    xent
  refine SepProp.entails_trans ?_ (pure_intro ⟨hF, h9, hP⟩)
  simp only [PW.rest, J]
  conv => rhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
  refine SepProp.entails_trans ?_ (pure_intro hfa)
  xent

variable (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (PR : ConLecheX86.Prove.Env.EnvImg → Store → PassViewB) (PL : PassLive) (QV : TablesView)
  (BK : BlockRel) (nd : Nat)

def Regs (w : PW) (a : IArgs T TailA) (t s : MachineData) (fe : EnvV) (σ : RState) (x : KImg T.V) (φ : Nat)
    (rt : BitVec 64) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧
    s.regs.rbx.toBitVec = a.a.pp ∧ s.regs.rbp.toBitVec = w.p1 ∧ s.regs.r12.toBitVec = a.a.qa ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (tailXC T L PR PL QV BK nd).args a s0 ∧
      (tailXC T L PR PL QV BK nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    PW.facts a.a.R a.a.b a.a.block a.a.pp a.a.q a.a.r1 a.a.r2 a.a.Ex w ∧ GenFacts T w a ∧
    KRep T.V fe x σ ∧ IGeom T a.x x ∧ KAcc T.V a.S a.B x ∧ a.σ.store.Ext σ.store ∧ φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ.store a.x.img x.img ∧
    a.rt.toNat ≤ rt.toNat ∧ IbRoomOK a.rb rt a.rl

def DoneN (a : IArgs T TailA) (σ : RState) : Prop :=
  (@checkBlockFlags RState T.I (qv T a) : RM Unit) a.σ = .ok ((), σ)

def DoneR (a : IArgs T TailA) (g : GR T) : Prop :=
  ∃ σ1 σ2 σ3 σ4 σ5 : RState,
    (@checkBlockFlags RState T.I (qv T a) : RM Unit) a.σ = .ok ((), σ1) ∧
    (@checkBlockBoundF2 RState T.I a.a.mode a.fe a.a.q.p : RM Unit) σ1 = .ok ((), σ2) ∧
    (@checkBlockIdxSortsF2 RState T.I a.a.mode a.fe a.a.q.p a.a.q.p.members : RM Unit) σ2 = .ok ((), σ3) ∧
    (@checkBlockRecF2 RState T.I a.a.mode (consBlockCtors a.a.q.p.nP a.a.q.p.ctorGroups a.fe) a.a.q.p
      (blockNestedBit a.a.q.p a.a.q.kinds) a.a.q.params a.a.q.tbl a.a.q.rd a.a.q.cls a.a.block : RM _)
      (Nat.repeat (@IndCtx.bumpGen RState T.I) (a.a.q.p.ctorGroups.foldl (fun n cg => n + cg.2.length) 0) σ3) =
        .ok ((g.fe2b, g.gs), σ4) ∧
    (streamKCheck (σ := RState) a.a.q.p a.a.q.p.recs g.gs : RM Unit) σ4 = .ok ((), σ5) ∧
    g.σ = Nat.repeat (@IndCtx.bumpGen RState T.I) (consBlockRecsBareTemp a.a.q.p 0 g.gs g.fe2b []).2.length σ5

variable (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop)

def RecsFacts (w : PW) (a : IArgs T TailA) (g : GR T) : Prop :=
  g.gs' = (if a.a.q.p.noRules then ruleOutAll g.gs else g.gs) ∧ ROAcc g.Rx ∧
    ((Dgen.ownCells g.Rx ∗ g.J) ⊢ memRegion a.rt (g.rt.toNat - a.rt.toNat)) ∧
    g.fe2b.ovl.length < 2 ^ 64 ∧
    RecsIn (g.Rx ++ w.Rn ++ a.a.R) w.p1 g.o a.a.q.p.recs g.gs' ∧
    (∀ rc ∈ a.a.q.p.recs, RcLive g.σ.store rc) ∧ (∀ e ∈ g.gs', GLive g.σ.store e) ∧
    (∀ e ∈ g.gs', (g.σ.store.decNs e.1.levelParams).isSome) ∧
    (∃ st0 : Store, G2.LookupOK st0 g.fe2b ∧ st0.Ext g.σ.store) ∧
    ∀ j (hj : j < a.a.q.p.recs.length) (hg : j < g.gs'.length) (e : List (BitVec 64)),
      InRO (g.Rx ++ w.Rn ++ a.a.R) (g.o + BitVec.ofNat 64 (8 + 32 * j)) e → e.length = oeWordsS →
        FR g.σ.store (g.Rx ++ w.Rn ++ a.a.R) (oeTmaj e) g.gs'[j].2.1 a.a.q.p.recs[j].rP

def FrameM (w : PW) (a : IArgs T TailA) (R : SepProp) (ra : Int64) (t s : MachineData) (x : KImg T.V) (φ : Nat)
    (rt : BitVec 64) (L0 Rm : SepProp) : SepProp :=
  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ L0 ∗
    ROCells (w.Rn ++ a.a.R) ∗ a.a.b.cells ∗ PW.rest a.a.pp a.a.q w ∗ QV a.a.pa0 a.a.p0 a.a.qa a.a.Q a.a.q1 a.a.q2 ∗
    KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb rt a.rl ∗ Rm ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def cuts (w : PW) (a : IArgs T TailA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_check_block_tail"
    | .nofl _ => "ib_check_block_tail__noflags"
    | .recs _ => "ib_check_block_tail__recs"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (tailXC T L PR PL QV BK nd).args a s ∧
        (tailXC T L PR PL QV BK nd).acc a s ∧ PW.facts a.a.R a.a.b a.a.block a.a.pp a.a.q a.a.r1 a.a.r2 a.a.Ex w ∧ GenFacts T w a
    | .nofl g => fun s => Regs T L PR PL QV BK nd w a t s a.fe g.σ g.x g.φ g.rt ∧ DoneN T a g.σ ∧
        Nest.EnvPfxKeep a.a.Ex (L.img g.x.env)
    | .recs g => fun s => Regs T L PR PL QV BK nd w a t s (feB T g a.a.q.p) g.σ g.x g.φ g.rt ∧
        s.regs.r13.toBitVec = g.o ∧ DoneR T a g ∧ RecsFacts T FR w a g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
          (ROCells (w.Rn ++ a.a.R) ∗ a.a.b.cells ∗ PW.rest a.a.pp a.a.q w ∗
            QV a.a.pa0 a.a.p0 a.a.qa a.a.Q a.a.q1 a.a.q2) ∗
          memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R))
    | .nofl g => fun s => SepProp.Satisfies (FrameM T QV w a R ra t s g.x g.φ g.rt
        (memRegion s.regs.rsp.toBitVec 8) (memRegion a.rt (g.rt.toNat - a.rt.toNat)))
    | .recs g => fun s => SepProp.Satisfies (FrameM T QV w a R ra t s g.x g.φ g.rt
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 g.fe2b.ovl.length) (Dgen.ownCells g.Rx ∗ g.J))
  meas
    | .entry => fun _ => 2
    | .nofl _ => fun _ => 1
    | .recs _ => fun _ => 0

end ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail
