import ConLecheX86.F2.Prove.F11.Nest.CtorsCs
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F11.Leaf.FamKeyModel2
import ConLecheX86.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.Nest.NestLemmas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.CtorsRoot
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode (fnIbNestCtors)

/-- `xcallIEm hc with y (frame := f)`: a call to an `ibEC` function (`wpS_callIE`; GroupCtors' `xcallIE`, the same
text). -/
local syntax "xcallIEm " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIEm $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-- `xcallX hc with y (frame := f)`: a call to a function in the form `xa (rmC ..) p` (`Leaf.wpS_callKX`; FamKey's
local macro, the same text). -/
local syntax "xcallX " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallX $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.Leaf.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15
      ?hregs ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

variable [XHost] (T : TierI)

namespace MinParts

/-! ## The LPS place of the call -/

/-- Where `inst_lparams` finds the entry's list: read-only beside BLOCK (`.blk`), in the environment's image
(`.env`). -/
def lkLoc : NLk → BitVec 64 → Leaf.KsLoc
  | .blk _, A => .ro A
  | .env _, A => .env A

omit [XHost] in
theorem lkLoc_addr (lk : NLk) (A : BitVec 64) : (lkLoc lk A).addr = A := by
  cases lk <;> rfl

/-- The list's cells for the call, out of the cells beside the CS words (`nlkXc`). -/
theorem lk_dup (lk : NLk) (A : BitVec 64) (ks : List Handle) (us : Handle) (vs : List Handle)
    (e : Handle) (c : Nat) (hacc : lk.acc) (hloc : nlkLoc lk A ks) :
    nlkXc lk ⊢ nlkXc lk ∗ (ConLecheX86.F2.Prove.F11.Leaf.ilpSig c).xcells ⟨ks, us, vs, e, lkLoc lk A⟩ := by
  cases lk with
  | blk b =>
    show b.cells ⊢ b.cells ∗ LpsRO A ks
    rw [sepConj_comm]
    exact blk_lpsRO hloc hacc.1 hacc.2.1
  | env E =>
    show emp ⊢ emp ∗ emp
    rw [sepConj_emp]
    exact SepProp.entails_refl _

omit [XHost] in
/-- **A level-parameter list inside BLOCK does not wrap past `2^64`**: its place `A = bb + 8 l` with
`l + lpsWords |ks| ≤ top ≤ |bw|` (`Blk.LpsL`, `F1.Decl.LpsAt`), BLOCK's words not wrapping, and the list's
`4 (|ks| + 1)` bytes inside its `8 lpsWords |ks|`. What `Leaf.ilpXA`'s `.ro A` arm asks. -/
theorem blk_xa {b : Blk} {A : BitVec 64} {ks : List Handle} (hL : b.LpsL A ks) (htop : b.top ≤ b.bw.length)
    (hnw : b.bb.toNat + 8 * b.bw.length < 2 ^ 64) : A.toNat + 4 * (ks.length + 1) ≤ 2 ^ 64 := by
  obtain ⟨l, rfl, hlps⟩ := hL
  have h1 := hlps.1
  unfold ConLecheX86.Prove.F1.Decl.lpsWords at h1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-- The call's image fact (`ilpXA`): the no-wrap of a list in BLOCK (`blk_xa`), the tie at the call's image for
an environment list. -/
theorem lk_xa (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (lk : NLk) (A : BitVec 64) (ks : List Handle) (xi : KImg T.V)
    (hacc : lk.acc) (htie : ConLecheX86.F2.Prove.F11.Nest.NLk.tie T EL lk xi) (hloc : nlkLoc lk A ks) :
    match lkLoc lk A with
    | .ro A' => A'.toNat + 4 * (ks.length + 1) ≤ 2 ^ 64
    | .env A' => Leaf.EnvListAt (EL.img xi.env) A' ks := by
  cases lk with
  | blk b => exact blk_xa hloc hacc.2.1 hacc.2.2
  | env E =>
    have h : EL.img xi.env = E := htie
    show Leaf.EnvListAt (EL.img xi.env) A ks
    rw [h]
    exact hloc

/-! ## Small facts -/

omit [XHost] in
theorem sat_pure' {m : Mem 64} {φ : Prop} {P : SepProp} (h : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  obtain ⟨hh, hp, hk⟩ := h
  rw [pure_sepConj] at hp
  exact ⟨hp.1, hh, hp.2, hk⟩

omit [XHost] in
theorem viewLs_ext' {st st' : Store} (hx : st.Ext st') {h : Nat} {vs : List Handle} (hv : st.viewLs? h = some vs) :
    st'.viewLs? h = some vs := by
  have hn : st.node? h = some (.ls vs) := by
    cases hn : st.node? h with
    | none => simp [Store.viewLs?, hn] at hv
    | some w => cases w <;> simp_all [Store.viewLs?]
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hn' : st'.node? h = some (.ls vs) := by
    simp only [Store.node?, Option.map_eq_some_iff]; exact ⟨ent, hx.nodes _ _ he, hnode⟩
  simp [Store.viewLs?, hn']

omit [XHost] in
theorem ext_trans {a b c : Store} (h1 : a.Ext b) (h2 : b.Ext c) : a.Ext c :=
  ⟨fun h e he => h2.nodes h e (h1.nodes h e he), Nat.le_trans h1.top h2.top, h2.cap.trans h1.cap, h2.ctx.trans h1.ctx⟩

omit [XHost] in
theorem igeom_trans {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) : IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

theorem racc_mono' {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; lia

omit [XHost] in
theorem fw11 (F : BitVec 64) (fw : List (BitVec 64)) (h : fw.length = 11) :
    (F ↦₆₄* fw) = ((F ↦₆₄ fw.getD 0 0#64) ∗ ((F + 8#64) ↦₆₄ fw.getD 1 0#64) ∗ ((F + 16#64) ↦₆₄ fw.getD 2 0#64) ∗
      ((F + 24#64) ↦₆₄ fw.getD 3 0#64) ∗ ((F + 32#64) ↦₆₄ fw.getD 4 0#64) ∗ ((F + 40#64) ↦₆₄ fw.getD 5 0#64) ∗
      ((F + 48#64) ↦₆₄ fw.getD 6 0#64) ∗ ((F + 56#64) ↦₆₄ fw.getD 7 0#64) ∗ ((F + 64#64) ↦₆₄ fw.getD 8 0#64) ∗
      ((F + 72#64) ↦₆₄ fw.getD 9 0#64) ∗ ((F + 80#64) ↦₆₄ fw.getD 10 0#64)) := by
  rcases fw with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, _ | ⟨f5, _ | ⟨f6, _ | ⟨f7, _ | ⟨f8, _ | ⟨f9,
    _ | ⟨f10, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals (try (simp only [List.length_cons, List.length_nil] at h <;> lia))
  simp [BitVec.add_assoc]

/-- The seven raw slot words of `FrameLb` (slots 2 .. 8) as seven 8-byte regions. -/
theorem slots7 (b : BitVec 64) : memRegion (b + 16#64) 56 =
    memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗
      memRegion (b + 48#64) 8 ∗ memRegion (b + 56#64) 8 ∗ memRegion (b + 64#64) 8 := by
  have e1 : b + 16#64 + BitVec.ofNat 64 8 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 24#64 + BitVec.ofNat 64 8 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 32#64 + BitVec.ofNat 64 8 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 40#64 + BitVec.ofNat 64 8 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 48#64 + BitVec.ofNat 64 8 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 56#64 + BitVec.ofNat 64 8 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ConLecheX86.Prove.F11.Nest.msplit (b + 16#64) (i := 8) (j := 48) (n := 56) rfl (by lia), e1,
    ConLecheX86.Prove.F11.Nest.msplit (b + 24#64) (i := 8) (j := 40) (n := 48) rfl (by lia), e2,
    ConLecheX86.Prove.F11.Nest.msplit (b + 32#64) (i := 8) (j := 32) (n := 40) rfl (by lia), e3,
    ConLecheX86.Prove.F11.Nest.msplit (b + 40#64) (i := 8) (j := 24) (n := 32) rfl (by lia), e4,
    ConLecheX86.Prove.F11.Nest.msplit (b + 48#64) (i := 8) (j := 16) (n := 24) rfl (by lia), e5,
    ConLecheX86.Prove.F11.Nest.msplit (b + 56#64) (i := 8) (j := 8) (n := 16) rfl (by lia), e6]

omit [XHost] in
theorem ent_via {X A A' Y Z : SepProp} (h : A ⊢ A') (h1 : X ⊢ A ∗ Y) (h2 : A' ∗ Y ⊢ Z) : X ⊢ Z :=
  SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left h) h2)

/-! ## The model: the entry's steps up to the fuel's choice -/

section Model

variable {σ : Type} [IndCtx σ]

omit [XHost] in
/-- **The entry up to `ensure_sort`**: `nameNodup` passed, `inst_lparams`, a crest, `infer`, `ensure_sort` done; the
rest is `afterES`. -/
theorem min_model (p : Fx) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat)) (ns : NestState)
    (outs : List (List NestFieldKind × Handle)) {s0 s1 s2 s3 s4 : σ} {cty cr ty u : Handle}
    (hnn : nameNodup cv.levelParams = true)
    (h1 : (instLPFastF2 coreWalkFuel cv.levelParams p.us cv.type : AM σ Handle) s0 = .ok (cty, s1))
    (h2 : (nestCrestF2 p.names p.us p.ds p.holes cty : AM σ (Option Handle)) s1 = .ok (some cr, s2))
    (h3 : (inferTypeCore p.mode p.fe checkFuel p.hi cr : AM σ Handle) s2 = .ok (ty, s3))
    (h4 : (ensureSortCore p.mode p.fe checkFuel p.hi ty : AM σ Handle) s3 = .ok (u, s4)) :
    (runC p ((cv, nF) :: cs') ns outs : AM σ Out) s0 = (afterES p cv nF cs' outs cr ns : AM σ Out) s4 := by
  rw [nestCtors_cons, if_neg (by simp [hnn])]
  simp only [ConLecheX86.F2.Prove.F11.Leaf.FamKeyModel.bind_of h1, ConLecheX86.F2.Prove.F11.Leaf.FamKeyModel.bind_of h2]
  simp only [afterCrest, ConLecheX86.F2.Prove.F11.Leaf.FamKeyModel.bind_of h3, ConLecheX86.F2.Prove.F11.Leaf.FamKeyModel.bind_of h4]

omit [XHost] in
/-- Inside a frame the fuel's choice is the frame's fuel. -/
theorem afterES_nonroot (p : Fx) (hr : p.root = false) (cv : CValH) (nF : Nat) (cs' : List (CValH × Nat))
    (outs : List (List NestFieldKind × Handle)) (crest : Handle) (ns : NestState) :
    (afterES p cv nF cs' outs crest ns : AM σ Out) = atFuel p cv nF cs' outs crest ns p.fuel := by
  unfold afterES atFuel
  rw [dif_neg (by simp [hr])]

end Model

end MinParts

namespace Regions

open MinParts

set_option maxHeartbeats 8000000 in
theorem r_min_core (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd c : Nat) (root : Bool) (Fb : Nat) {k : Nat}
    (hk : XInfixAt fnIbNestCtors k) (hc : c + 112 ≤ cStackSlack)
    (hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T EL c).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcr : (ncrKC T c).Meets 0 (Kraken.Labels.label! "ib_nest_crest"))
    (hin : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hwf : (CtorsCuts.walkFuelK T c).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (x : IArgs T NCsA) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (g : Gh T.V) (cv : CValH)
    (nF : Nat) (cs' : List (CValH × Nat)) :
    (cuts2 T EL nd root Fb x R ra t).Region ((ncsC T EL nd).Outcome 0 x R ra t) (.min i g cv nF cs') := by
  xenter hk
  obtain ⟨⟨hregs, hcom, hre, hr12, hile, hr13, houts, hlen, hs0, hs1⟩, hfr, hent, hnn, hrcx, ⟨A, hrdi, hloc⟩,
    ⟨vs, hvs, hrdx⟩, hrun⟩ := hpre
  have htie := hre.tie
  have hb : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 104#64 := by rw [hregs.rbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hslack : cStackSlack = 331776 := rfl
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hcom.guard; have := hcom.slack; lia
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := hcom.area.guard h104
  have hrb : RdOK s.regs.rbp.toBitVec (104 + 8) := by rw [hregs.rbp]; exact hsr
  have hwb : WrOK s.regs.rbp.toBitVec (104 + 8) := by rw [hregs.rbp]; exact hsw
  have hi : i < x.a.cs.length := by
    have h := congrArg List.length hent
    simp only [List.length_drop, List.length_cons] at h; lia
  have hci : x.a.cs[i] = (cv, nF) := by
    have h1 : (x.a.cs.drop i)[0]? = some (cv, nF) := by rw [hent]; rfl
    rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hi] at h1
    exact Option.some.inj h1
  rw [FrameL_rel hb]
  simp only [FrameLb]
  intro m hm
  rw [slots7, memRegion_eight (s.regs.rbp.toBitVec + 24#64), memRegion_eight (s.regs.rbp.toBitVec + 32#64),
    memRegion_eight (s.regs.rbp.toBitVec + 40#64), memRegion_eight (s.regs.rbp.toBitVec + 48#64),
    memRegion_eight (s.regs.rbp.toBitVec + 56#64), memRegion_eight (s.regs.rbp.toBitVec + 64#64)] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hm
  obtain ⟨w3, hm⟩ := sat_ex hm
  obtain ⟨w4, hm⟩ := sat_ex hm
  obtain ⟨w5, hm⟩ := sat_ex hm
  obtain ⟨w6, hm⟩ := sat_ex hm
  obtain ⟨w7, hm⟩ := sat_ex hm
  obtain ⟨w8, hm⟩ := sat_ex hm
  simp only [Img, ncsSig, FrameCells, sepExists_sepConj_left, sepExists_sepConj_right] at hm
  obtain ⟨fw, hm⟩ := sat_ex hm
  simp only [sepConj_assoc, sepConj_pure_left_comm] at hm
  obtain ⟨⟨hfl, hf0, hf1, hf2, hf3, hf5, hf7, hhn, hf9, hf10, hF128⟩, hm⟩ := sat_pure' hm
  simp only [csLk_eq, CsRO, sepExists_sepConj_left, sepExists_sepConj_right] at hm
  obtain ⟨cw, hm⟩ := sat_ex hm
  simp only [sepConj_assoc, sepConj_pure_left_comm] at hm
  obtain ⟨⟨hrep, hlps, hcsr⟩, hm⟩ := sat_pure' hm
  have hcw : 3 * i + 3 ≤ cw.length := by have := hrep.1; lia
  rw [cs_entry x.a.CS cw i hcw, fw11 x.a.F fw hfl] at hm
  refine (show wpS _ _ _ s (SepProp.Satisfies _) from ?_) m hm
  clear hm
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 := hfr
  have hr0 := t.regs.rsp.toBitVec.isLt
  have hsp8 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hal16 := hcom.al
  have hg0 := hcom.guard
  have hsl0 := hcom.slack
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have hb' := hcom.area.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb'
  have hr13a : RdOK s.regs.r13.toBitVec 24 := by
    refine hcsr.within ?_
    have h32 := hcom.cs32
    have hl := hrep.1
    have e : s.regs.r13.toBitVec - x.a.CS = BitVec.ofNat 64 (24 * i) := by rw [hr13]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    lia
  have hrF : ∀ o : Nat, o + 8 ≤ 128 → RdOK (s.regs.rbx.toBitVec + BitVec.ofNat 64 o) 8 := by
    intro o ho
    refine hF128.within ?_
    rw [show s.regs.rbx.toBitVec + BitVec.ofNat 64 o - x.a.F = BitVec.ofNat 64 o by rw [hregs.rbx]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    lia
  have hrF16 : RdOK (s.regs.rbx.toBitVec + 16#64) 8 := hrF 16 (by lia)
  have hrF24 : RdOK (s.regs.rbx.toBitVec + 24#64) 8 := hrF 24 (by lia)
  have hrF48 : RdOK (s.regs.rbx.toBitVec + 48#64) 8 := hrF 48 (by lia)
  have hrF56 : RdOK (s.regs.rbx.toBitVec + 56#64) 8 := hrF 56 (by lia)
  have hrF72 : RdOK (s.regs.rbx.toBitVec + 72#64) 8 := hrF 72 (by lia)
  have hrF80 : RdOK (s.regs.rbx.toBitVec + 80#64) 8 := hrF 80 (by lia)
  have hrd16 : RdOK (s.regs.rbp.toBitVec + 16#64) 8 := by
    refine hrb.within ?_
    rw [show s.regs.rbp.toBitVec + 16#64 - s.regs.rbp.toBitVec = 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide
  have hwr16 : WrOK (s.regs.rbp.toBitVec + 16#64) 8 := by
    refine hwb.within ?_
    rw [show s.regs.rbp.toBitVec + 16#64 - s.regs.rbp.toBitVec = 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide
  have hus32 := hcom.us32
  have hrcxB : s.regs.rcx.toBitVec = BitVec.ofNat 64 x.a.fr.us := by
    apply BitVec.eq_of_toNat_eq; rw [hrcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hty : LiveE g.σc.store cv.type :=
    LiveE.ext hre.ext (hcom.tyLive (cv, nF) (by rw [← hci]; exact List.getElem_mem hi))
  have hcty : (BitVec.setWidth 32 (cw.getD (3 * i) 0#64 >>> 32)).toNat = cv.type := by
    have := (hrep.2 i hi).2.1; rw [hci] at this; exact this
  have hφc : g.φc ≤ fuelTop := Nat.le_trans hre.fuel hcom.fuel
  rw [← hr13, ← hregs.rbx]
  xrun hk
  xcallX hil with (⟨x.S, x.B, x.fe, g.xc, g.σc, g.φc, false, x.lo, x.lim,
      ⟨cv.lps, x.a.fr.us, vs, cv.type, lkLoc x.a.lk A⟩⟩ : KArgs T.V Leaf.ILA) (frame := F1)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    exact ent_via (lk_dup x.a.lk A cv.lps x.a.fr.us vs cv.type c hcom.lkacc hloc) (by xent) (by xent)
  case h14 => rw [hregs.r14, hcom.r14]
  case h15 => rw [hregs.r15, hcom.r15]
  case hregs =>
    refine ⟨?_, ?_, hvs, hrdx, ?_, hty⟩
    · rw [lkLoc_addr]; exact hrdi
    · show s.regs.r15.toBitVec + s.regs.rcx.toBitVec * 4#64 + 16#64 =
        s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * x.a.fr.us + 16)
      rw [hrcxB, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD (3 * i) 0#64 >>> 32))).toNat = cv.type
      rw [BitVec.toNat_setWidth, hcty]; exact Nat.mod_eq_of_lt (by have := (BitVec.setWidth 32 (cw.getD (3 * i) 0#64 >>> 32)).isLt; lia)
  case hxa => exact lk_xa T EL x.a.lk A cv.lps g.xc hcom.lkacc htie hloc
  case hrep => exact hre.rep
  case hn => exact hφc
  case htop => exact hφc
  case hlo => exact hcom.slack
  case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hre.acc
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => exact hregs.df
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    rw [out_eq]
    exact ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' (by rw [ConLecheX86.Prove.F7.callEntry_r14]; exact hregs.r14)
      (by rw [ConLecheX86.Prove.F7.callEntry_r15]; exact hregs.r15) hregs.kept (end_any hm' (by xent))
  case hret =>
    intro s2 v2 σ2 x2 φ2 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hv2 : s2.regs.rax.toBitVec.toNat = v2 := hres1.1
    have hl2 : LiveE σ2.store v2 := hres1.2
    have hv32 : (v2 : Nat) < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hl2
    have hX2 : x.σ.store.Ext σ2.store := ext_trans hre.ext hext1
    have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hre.ext) hext1 hre.ext_pk hext1_pk)
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xrun hk
    xcallIEm hcr with (⟨x.S, x.B, x.fe, x2, σ2, φ2, x.lo, x.lim, x.rb, g.rtc, x.rl,
        ⟨fw.getD 6 0#64, x.a.fr.names, x.a.fr.us, s.regs.rbx.toBitVec + 88#64, x.a.fr.ds, x.a.fr.holes, v2⟩⟩ :
        IArgs T CrA) (frame := F2)
    case hmem =>
      simp only [IAt, crSig, crSig0]
      xent
    case h14 => rw [hregs.r14, hcom.r14]
    case h15 => rw [hregs.r15, hcom.r15]
    case hregs =>
      refine ⟨⟨rfl, hf7, hf3, hus32, by rw [viewLs_ext' hext1 hvs]; rfl, rfl, ?_, hl2,
        Replace.FvMapOK.mono hX2 hcom.keyMap⟩, hcom.names59⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = v2
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hv2, Nat.mod_eq_of_lt hv32,
        Nat.mod_eq_of_lt (Nat.lt_trans hv32 (by decide))]
    case hxargs => trivial
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hφ1 hφc
    case hlo => exact hcom.slack
    case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hre.roomOK
    case hacc => exact hre.acc.of_geom hgeo1
    case hracc => exact hre.racc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hregs.df
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      rw [out_eq]
      exact ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' (by rw [ConLecheX86.Prove.F7.callEntry_r14]; exact hregs.r14)
        (by rw [ConLecheX86.Prove.F7.callEntry_r15]; exact hregs.r15) hregs.kept (end_any hm' (by xent))
    case hret =>
      intro s3 v3 σ3 x3 φ3 rt3 hM2 hres2 hrep2 hgeo2 hacc2 hext2 hφ2 hext2_pk hrt2 hroom2 henv2
      simp only [IAt, crSig, crSig0]
      xrun hk
      case ht =>
        xend
        rw [out_eq]
        exact ConLecheX86.F2.Prove.F11.ibKWC.out_end T GiveUp.reject hregs.r14 hregs.r15 (by first | rfl | exact hregs.df) hregs.kept
          (end_any hm (by xent))
      have hnz : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
      cases v3 with
      | none =>
        exfalso
        have hr3 : s3.regs.rax.toBitVec.toNat = 0 := hres2
        have e : s3.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hr3)
        rw [e] at hnz
        simp at hnz
      | some cr =>
      have hr3 : s3.regs.rax.toBitVec.toNat = cr ∧ LiveE σ3.store cr := hres2
      have hcr32 : (cr : Nat) < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hr3.2
      have hX3 : x.σ.store.Ext σ3.store := ext_trans hX2 hext2
      have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext2 hX2_pk hext2_pk)
      have hzx3 : (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = cr := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr3.1, Nat.mod_eq_of_lt hcr32,
          Nat.mod_eq_of_lt (Nat.lt_trans hcr32 (by decide))]
      xrun hk
      xcallK hin with (⟨x.S, x.B, x.fe, x3, σ3, φ3, false, x.lo, x.lim, ⟨cr, false, x.a.fr.hi⟩⟩ :
          KArgs T.V HFD) (frame := F3)
      case hmem =>
        delta ConLecheX86.F2.Prove.F7.KAt
        dsimp only
        xent
      case h14 => rw [hregs.r14, hcom.r14]
      case h15 => rw [hregs.r15, hcom.r15]
      case hregs =>
        exact ⟨hzx3, rfl, hf2, hr3.2⟩
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφc)
      case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφc)
      case hlo => exact hcom.slack
      case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hacc2
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hregs.df
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl ?_)
        rw [out_eq]
        exact ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' (by rw [ConLecheX86.Prove.F7.callEntry_r14]; exact hregs.r14)
          (by rw [ConLecheX86.Prove.F7.callEntry_r15]; exact hregs.r15) hregs.kept (end_any hm' (by xent))
      case hret =>
        intro s4 v4 σ4 x4 φ4 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        have hr4 : s4.regs.rax.toBitVec.toNat = v4 ∧ LiveE σ4.store v4 := hres3
        have hv4 : (v4 : Nat) < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hr4.2
        delta ConLecheX86.F2.Prove.F7.KAt
        dsimp only
        xrun hk
        xcallK hes with (⟨x.S, x.B, x.fe, x4, σ4, φ4, false, x.lo, x.lim, ⟨v4, x.a.fr.hi⟩⟩ :
            KArgs T.V HD) (frame := F4)
        case hmem =>
          delta ConLecheX86.F2.Prove.F7.KAt
          dsimp only
          xent
        case h14 => rw [hregs.r14, hcom.r14]
        case h15 => rw [hregs.r15, hcom.r15]
        case hregs =>
          refine ⟨?_, hf2, hr4.2⟩
          show (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = v4
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr4.1, Nat.mod_eq_of_lt hv4,
            Nat.mod_eq_of_lt (Nat.lt_trans hv4 (by decide))]
        case hrep => exact hrep3
        case hn => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφc))
        case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφc))
        case hlo => exact hcom.slack
        case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hacc => exact hacc2.of_geom hgeo3
        case hxacc => trivial
        case harea => exact harea'
        case hal => exact hal'
        case hdf => first | rfl | exact hregs.df
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl ?_)
          rw [out_eq]
          exact ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' (by rw [ConLecheX86.Prove.F7.callEntry_r14]; exact hregs.r14)
            (by rw [ConLecheX86.Prove.F7.callEntry_r15]; exact hregs.r15) hregs.kept (end_any hm' (by xent))
        case hret =>
          intro s5 v5 σ5 x5 φ5 hM4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
          delta ConLecheX86.F2.Prove.F7.KAt
          dsimp only
          have hr5 : LiveE σ5.store cr := LiveE.ext (ext_trans hext3 hext4) hr3.2
          have hXg5 : g.σc.store.Ext σ5.store := ext_trans (ext_trans (ext_trans hext1 hext2) hext3) hext4
          have hXg5_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ext_trans (ext_trans hext1 hext2) hext3) hext4 (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ext_trans hext1 hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) hext3_pk) hext4_pk)
          have hgeo5 : IGeom T x.x x5 := igeom_trans T (igeom_trans T (igeom_trans T (igeom_trans T hre.geom
            (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1)) hgeo2) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3)) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo4)
          have hacc5 : KAcc T.V x.S x.B x5 := (hacc2.of_geom hgeo3).of_geom hgeo4
          have henv5 : x5.env = g.xc.env :=
            hgeo4.2.2.1.trans (hgeo3.2.2.1.trans ((show x3.env = x2.env from henv2).trans hgeo1.2.2.1))
          have hφ5 : φ5 ≤ x.φ := Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hre.fuel)))
          have hslot2 : BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec) = BitVec.ofNat 64 cr := by
            apply BitVec.eq_of_toNat_eq; rw [hzx3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
          have h1 : @instLPFastF2 RState T.I coreWalkFuel cv.levelParams (px T x).us cv.type g.σc = .ok (v2, σ2) :=
            (@ConLecheX86.F2.Prove.F11.Leaf.FamKeyModel.instLP_eq RState T.I g.σc x.a.fr.us vs (by rw [T.store_eq]; exact hvs) cv.lps
              cv.type).trans hM1
          have h3 : @inferTypeCore RState T.I (px T x).mode (px T x).fe checkFuel (px T x).hi cr σ3 =
              .ok (v4, σ4) := by
            show T.I.infer x.fe x.a.fr.hi cr σ3 = _
            rw [T.infer_eq]
            exact hM3
          have h4 : @ensureSortCore RState T.I (px T x).mode (px T x).fe checkFuel (px T x).hi v4 σ4 =
              .ok (v5, σ5) := hM4
          have hES : MS T x x.σ = (@afterES RState T.I (px T x) cv nF cs' g.outs cr g.ns) σ5 :=
            hrun.trans (@min_model RState T.I (px T x) cv nF cs' g.ns g.outs _ _ _ _ _ _ _ _ _ hnn h1 hM2 h3 h4)
          have hFC : ((x.a.F ↦₆₄* fw) ∗ HsRO (fw.getD 4 0#64) x.a.fr.ds ∗ HsRO (fw.getD 6 0#64) x.a.fr.names ∗
              HsRO (fw.getD 8 0#64) x.a.fr.holes ∗ Rfv.FvOwn (x.a.F + 88#64) (.keyMap x.a.fr.ds x.a.fr.holes)) ⊢
              FrameCells x.a.F x.a.C x.a.P x.a.fr :=
            Entails.sepExists_right fw (pure_intro ⟨hfl, hf0, hf1, hf2, hf3, hf5, hf7, hhn, hf9, hf10, hF128⟩)
          have hCS : (x.a.CS ↦₆₄ᵣ* cw) ⊢ CsRO x.a.CS x.a.cs (nlkLoc x.a.lk) :=
            Entails.sepExists_right cw (pure_intro ⟨hrep, hlps, hcsr⟩)
          have hAny : (memRegion g.rtc (rt3.toNat - g.rtc.toNat) ∗ RoomBytes x.rt (g.rtc.toNat - x.rt.toNat)) ⊢
              RoomBytes x.rt (rt3.toNat - x.rt.toNat) := by
            rw [sepConj_comm]
            exact SepProp.entails_trans (sepConj_mono_right (roomSpan_of_mem _ _)) (roomSpan_join hre.rtle hrt2)
          xrun hk
          case ht =>
            have hz : fw.getD 10 0#64 = 0#64 := by assumption
            have hroot0 : x.a.fr.root = false := by
              cases hr : x.a.fr.root with
              | false => rfl
              | true =>
                rw [hr, if_pos rfl] at hf10
                rw [hf10] at hz
                exact absurd hz (by decide)
            have hMS : MS T x x.σ = (@atFuel RState T.I (px T x) cv nF cs' g.outs cr g.ns x.a.fr.fuel) σ5 := by
              rw [hES, @afterES_nonroot RState T.I (px T x) hroot0]; rfl
            xcut (Cut.fuel i ⟨σ5, x5, φ5, rt3, [BitVec.ofNat 64 x.a.cs.length, x.a.O,
                BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec), w8, w7, w6, w5, w4, w3], g.outs, g.ns⟩
                cv nF cs' cr x.a.fr.fuel)
            · refine ⟨⟨⟨by first | rfl | exact hregs.df, hregs.kept, hregs.r14, hregs.r15, hregs.rbx, hregs.rbp⟩,
                hcom, ⟨hrep4, hgeo5, ext_trans hre.ext hXg5, hφ5, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hre.ext) hXg5 hre.ext_pk hXg5_pk), hacc5, Nat.le_trans hre.rtle hrt2, hroom2,
                  racc_mono' hre.racc hrt2 hroom2.le2, hre.nsroom.mono hrt2,
                  fun o ho => LiveE.ext hXg5 (hre.olive o ho), tie_of_env T henv5 htie, henv5.trans hre.env⟩,
                hr12, hile, hr13, houts, rfl, rfl, rfl⟩, hfr, hent, hf9, fun _ => rfl, hslot2, hcr32, hr5, hMS⟩
            · rw [hregs.rbx, hr13] at hm
              rw [← fw11 x.a.F fw hfl, ← cs_entry x.a.CS cw i hcw] at hm
              have hm2 := SepProp.Satisfies.mono (ent_via hFC (by xent) (SepProp.entails_refl _)) hm
              have hm3 := SepProp.Satisfies.mono (ent_via hCS (by xent) (SepProp.entails_refl _)) hm2
              have hm3' := (SepProp.Satisfies.mono (show _ ⊢ (ConLecheX86.F2.Prove.F11.Leaf.ilpSig c).xcells
                ⟨cv.lps, x.a.fr.us, vs, cv.type, lkLoc x.a.lk A⟩ ∗ _ by xent) hm3).drop_left
              have hm4 := SepProp.Satisfies.mono (ent_via hAny (by xent) (SepProp.entails_refl _)) hm3'
              simp only [Img, ncsSig, csLk_eq]
              rw [FrameC_rel hb]
              simp only [FrameCb, List.getD_cons_zero, List.getD_cons_succ]
              xsep hm4
            · simp only [meas]; lia
          have hnz10 : (fw.getD 10 0#64 == 0#64) = false := by assumption
          have hroot1 : x.a.fr.root = true := by
            cases hr : x.a.fr.root with
            | true => rfl
            | false =>
              rw [hr, if_neg (by decide)] at hf10
              rw [hf10] at hnz10
              exact absurd hnz10 (by decide)
          xcallK hwf with (⟨x.S, x.B, x.fe, x5, σ5, φ5, false, x.lo, x.lim, ⟨cr⟩⟩ : KArgs T.V E1) (frame := F5)
          case hmem =>
            delta ConLecheX86.F2.Prove.F7.KAt
            dsimp only
            xent
          case h14 => rw [hregs.r14, hcom.r14]
          case h15 => rw [hregs.r15, hcom.r15]
          case hregs =>
            exact ⟨hzx3, hr5⟩
          case hrep => exact hrep4
          case hn => exact Nat.le_trans hφ5 hcom.fuel
          case htop => exact Nat.le_trans hφ5 hcom.fuel
          case hlo => exact hcom.slack
          case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
          case hacc => exact hacc5
          case hxacc => trivial
          case harea => exact harea'
          case hal => exact hal'
          case hdf => first | rfl | exact hregs.df
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl ?_)
            rw [out_eq]
            exact ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' (by rw [ConLecheX86.Prove.F7.callEntry_r14]; exact hregs.r14)
              (by rw [ConLecheX86.Prove.F7.callEntry_r15]; exact hregs.r15) hregs.kept (end_any hm' (by xent))
          case hret =>
            intro s6 v6 σ6 x6 φ6 hM5 hres5 hrep5 hgeo6 hext6 hφ6 hext6_pk
            delta ConLecheX86.F2.Prove.F7.KAt
            dsimp only
            have hXg6 : g.σc.store.Ext σ6.store := ext_trans hXg5 hext6
            have hXg6_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hXg5 hext6 hXg5_pk hext6_pk)
            have hgeo6' : IGeom T x.x x6 := igeom_trans T hgeo5 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo6)
            have hacc6 : KAcc T.V x.S x.B x6 := hacc5.of_geom hgeo6
            have henv6 : x6.env = g.xc.env := hgeo6.2.2.1.trans henv5
            have hφ6' : φ6 ≤ x.φ := Nat.le_trans hφ6 hφ5
            have hMS : MS T x x.σ = (@atFuel RState T.I (px T x) cv nF cs' g.outs cr g.ns v6) σ6 := by
              rw [hES, @afterES_root RState T.I (px T x) hroot1]
              exact ConLecheX86.F2.Prove.F11.Leaf.FamKeyModel.bind_of hM5
            have hAny6 : (memRegion g.rtc (rt3.toNat - g.rtc.toNat) ∗ RoomBytes x.rt (g.rtc.toNat - x.rt.toNat)) ⊢
                RoomBytes x.rt (rt3.toNat - x.rt.toNat) := by
              rw [sepConj_comm]
              exact SepProp.entails_trans (sepConj_mono_right (roomSpan_of_mem _ _)) (roomSpan_join hre.rtle hrt2)
            xrun hk
            xcut (Cut.fuel i ⟨σ6, x6, φ6, rt3, [BitVec.ofNat 64 x.a.cs.length, x.a.O,
                BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec), w8, w7, w6, w5, w4, w3], g.outs, g.ns⟩
                cv nF cs' cr v6)
            · refine ⟨⟨⟨by first | rfl | exact hregs.df, hregs.kept, hregs.r14, hregs.r15, hregs.rbx, hregs.rbp⟩,
                hcom, ⟨hrep5, hgeo6', ext_trans hre.ext hXg6, hφ6', (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hre.ext) hXg6 hre.ext_pk hXg6_pk), hacc6, Nat.le_trans hre.rtle hrt2, hroom2,
                  racc_mono' hre.racc hrt2 hroom2.le2, hre.nsroom.mono hrt2,
                  fun o ho => LiveE.ext hXg6 (hre.olive o ho), tie_of_env T henv6 htie, henv6.trans hre.env⟩,
                hr12, hile, hr13, houts, rfl, rfl, rfl⟩, hfr, hent, hres5, ?_, hslot2, hcr32,
                LiveE.ext hext6 hr5, hMS⟩
              intro hrf
              have e := hcom.rootP.1.trans hrf
              rw [hroot1] at e
              exact absurd e (by decide)
            · rw [hregs.rbx, hr13] at hm
              rw [← fw11 x.a.F fw hfl, ← cs_entry x.a.CS cw i hcw] at hm
              have hm2 := SepProp.Satisfies.mono (ent_via hFC (by xent) (SepProp.entails_refl _)) hm
              have hm3 := SepProp.Satisfies.mono (ent_via hCS (by xent) (SepProp.entails_refl _)) hm2
              have hm3' := (SepProp.Satisfies.mono (show _ ⊢ (ConLecheX86.F2.Prove.F11.Leaf.ilpSig c).xcells
                ⟨cv.lps, x.a.fr.us, vs, cv.type, lkLoc x.a.lk A⟩ ∗ _ by xent) hm3).drop_left
              have hm4 := SepProp.Satisfies.mono (ent_via hAny6 (by xent) (SepProp.entails_refl _)) hm3'
              simp only [Img, ncsSig, csLk_eq]
              rw [FrameC_rel hb]
              simp only [FrameCb, List.getD_cons_zero, List.getD_cons_succ]
              xsep hm4
            · simp only [meas]; lia

theorem r_min (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd c : Nat) (root : Bool) (Fb : Nat) : Stmt.r_min T EL nd c root Fb :=
  fun hk hc hil hcr hin hes hwf x R ra t i g cv nF cs' =>
    r_min_core T EL nd c root Fb hk hc hil hcr hin hes hwf x R ra t i g cv nF cs'

end Regions

end ConLecheX86.F2.Prove.F11.Nest.CtorsRoot
