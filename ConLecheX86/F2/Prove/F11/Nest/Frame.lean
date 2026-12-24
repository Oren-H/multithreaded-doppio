import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.Leaf.CloseTele
import ConLecheX86.Prove.F11.Nest.FrameForms
import ConLecheX86.Prove.F11.Nest.NestLemmas
import X86WP.Loop.Tactic
import X86WP.Heap.LendContract
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleModel
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Frame
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Frame

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode (fnIbNestFrame)

/-! ## The stack area and the frame's cells -/

theorem split8 {a a' : BitVec 64} {n m : Nat} (hm : m = 8 + n) (ha : a + 8#64 = a') (h : 8 + n ≤ 2 ^ 64) :
    memRegion a m = memRegion a 8 ∗ memRegion a' n := by
  subst hm; rw [memRegion_split a 8 n h, ← ha]

theorem memRegion_eight (a : BitVec 64) : memRegion a 8 ⊢ ∃∗ v : BitVec 64, a ↦₆₄ v := by
  rw [memRegion_eq_bytes (by decide)]
  rintro h ⟨bs, hb⟩
  dsimp only at hb
  rw [pure_sepConj] at hb
  obtain ⟨v, hv⟩ : ∃ v : BitVec 64, bytesW .W64 v = bs := by
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
    have hbb := Int.toBytes_bmod_ofBytes 8 (bs.map UInt8.ofBitVec) (by simp [hb.1])
    simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
    rw [show (2 : Nat) ^ 64 = 256 ^ 8 by decide, hbb]
    simp [List.map_map, Function.comp_def]
  refine ⟨v, ?_⟩
  show (a ↦₆₄ v).holds h
  have e : (a ↦₆₄ v) = (a ↦ₛ bytesW .W64 v) := ptsW_eq .W64 a v
  rw [e, hv]; exact hb.2

/-- The pure factor a call rule's `post` leaves one group in — behind the return cell, as `A ∗ ((⌜φ⌝ ∗ Y) ∗ Z)`
— brought to the FRONT of the assertion, where `wpS_pureL` takes it. The `Satisfies` form of `sat_pure_mid`. -/
theorem pure_mid_eq {φ : Prop} {A Y Z : SepProp} :
    A ∗ ((⌜φ⌝ ∗ Y) ∗ Z) = ⌜φ⌝ ∗ (A ∗ (Y ∗ Z)) := by
  rw [sepConj_assoc, ← sepConj_assoc, sepConj_comm A ⌜φ⌝, sepConj_assoc]

/-- The second factor brought to the front WITHOUT naming the rest. Two regions in one assertion are turned
into words by two lemma applications with this rewrite between them, so the long assertion is written out once
and the remainder stays a variable. -/
theorem sepConj_swap_left (A B C : SepProp) : A ∗ (B ∗ C) = B ∗ (A ∗ C) := by
  rw [← sepConj_assoc, sepConj_comm A B, sepConj_assoc]

theorem wpS_wordsK [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {F : SepProp} {a : BitVec 64} {k n : Nat} (hn : n = 8 * k) (hk : 8 * k ≤ 2 ^ 64)
    (h : ∀ ws : List (BitVec 64), ws.length = k →
      wpS p Q E s (SepProp.Satisfies ((a ↦₆₄* ws) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies (memRegion a n ∗ F)) := by
  subst hn
  intro m hm
  have hm' := SepProp.Satisfies.mono (sepConj_mono_left (slot_words a k hk)) hm
  rw [sepExists_sepConj] at hm'
  obtain ⟨hh, ⟨ws, hws⟩, hk2⟩ := hm'
  dsimp only at hws
  rw [sepConj_assoc, pure_sepConj] at hws
  exact h ws hws.1 m ⟨hh, hws.2, hk2⟩

/-- `n = 4 k` owned bytes at the front become `k` named 32-bit words — the names list `ib_alloc` just handed
back, which the `.names` cut carries as `NamesOut`'s `ws`. -/
theorem wpS_words32K [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {F : SepProp} {a : BitVec 64} {k n : Nat} (hn : n = 4 * k) (hk : 4 * k ≤ 2 ^ 64)
    (h : ∀ ws : List (BitVec 32), ws.length = k →
      wpS p Q E s (SepProp.Satisfies (X86WP.Heap.pointsToWords32 a ws ∗ F))) :
    wpS p Q E s (SepProp.Satisfies (memRegion a n ∗ F)) := by
  subst hn
  intro m hm
  have hm' := SepProp.Satisfies.mono
    (sepConj_mono_left (ConLecheX86.F2.Prove.F11.Leaf.CloseTele.region_words32 a k hk)) hm
  rw [sepExists_sepConj] at hm'
  obtain ⟨hh, ⟨ws, hws⟩, hk2⟩ := hm'
  dsimp only at hws
  rw [sepConj_assoc, pure_sepConj] at hws
  exact h ws hws.1 m ⟨hh, hws.2, hk2⟩

section GrpOpen
variable [XHost]

/-- The facts `GrpRO` carries about its words. -/
def GrpFacts (G : BitVec 64) (grp : List (Handle × Handle)) (ws : List (BitVec 64)) : Prop :=
  ws.length = grp.length ∧
    (∀ i (hi : i < grp.length), (lo32 ws i).toNat = (grp[i]).1 ∧ (hi32 ws i).toNat = (grp[i]).2) ∧
    RdOK G (8 * (grp.length + 1)) ∧ 8 * (grp.length + 1) ≤ 2 ^ 64

/-- A memory satisfying an existential view satisfies one of its instances. -/
theorem sat_sepExists {α : Sort _} {P : α → SepProp} {m : DataMem} (h : m ⊨ ∃∗ x, P x) :
    ∃ x, m ⊨ P x := by
  obtain ⟨hp, ⟨x, hx⟩, hk⟩ := h
  exact ⟨x, hp, hx, hk⟩

/-- A pure part in front of an assertion is a fact about the memory's ghost, not about the memory. -/
theorem sat_pure {φ : Prop} {P : SepProp} {m : DataMem} (h : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  rw [pure_sepConj] at h
  obtain ⟨hp, ⟨hφ, hP⟩, hk⟩ := h
  exact ⟨hφ, hp, hP, hk⟩

/-- **The group's record, closed again.** The inverse of `sat_grpRO`: a region that opened the view to read
`GRP_N` has to hand `GrpRO` back to the cut it jumps to. `GrpRO`'s body is `GrpFacts`' conjunction verbatim, so the facts the opening returned are accepted as they stand. -/
theorem grpRO_close {G : BitVec 64} {grp : List (Handle × Handle)} {ws : List (BitVec 64)}
    (hf : GrpFacts G grp ws) :
    ((G ↦₆₄ᵣ BitVec.ofNat 64 grp.length) ∗ ((G + 8#64) ↦₆₄ᵣ* ws)) ⊢ GrpRO G grp := by
  unfold GrpRO
  exact entails_trans (pure_intro hf)
    (sepExists_intro (P := fun ws : List (BitVec 64) => ⌜ws.length = grp.length ∧
        (∀ i (hi : i < grp.length), (lo32 ws i).toNat = (grp[i]).1 ∧ (hi32 ws i).toNat = (grp[i]).2) ∧
        RdOK G (8 * (grp.length + 1)) ∧ 8 * (grp.length + 1) ≤ 2 ^ 64⌝ ∗
      (G ↦₆₄ᵣ BitVec.ofNat 64 grp.length) ∗ ((G + 8#64) ↦₆₄ᵣ* ws)) ws)

/-- **The group's record, opened.** `GrpRO` hides its words behind an `∃∗`, so the count word `GRP_N` that the
entry reads is not visible to `xstep`. This takes the words out of a memory that satisfies the view; the region
proof then goes through `wpS_exists`, which turns "for the words of THIS memory" into "for all words". -/
theorem sat_grpRO {G : BitVec 64} {grp : List (Handle × Handle)} {Q : SepProp} {m : DataMem}
    (h : m ⊨ GrpRO G grp ∗ Q) :
    ∃ ws : List (BitVec 64), GrpFacts G grp ws ∧
      m ⊨ ((G ↦₆₄ᵣ BitVec.ofNat 64 grp.length) ∗ ((G + 8#64) ↦₆₄ᵣ* ws)) ∗ Q := by
  unfold GrpRO at h
  rw [sepExists_sepConj_left] at h
  obtain ⟨ws, hw⟩ := sat_sepExists h
  rw [sepConj_assoc] at hw
  obtain ⟨hf, hm⟩ := sat_pure hw
  exact ⟨ws, hf, hm⟩

end GrpOpen

theorem lends_words64 : ∀ (a : BitVec 64) (ws : List (BitVec 64)), Lends (a ↦₆₄* ws) (a ↦₆₄ᵣ* ws)
  | _, [] => by rw [pointsToWords64_nil, pointsToWords64RO_nil]; exact Lends.emp
  | a, w :: ws => by
    rw [pointsToWords64_cons, pointsToWords64RO_cons]
    exact Lends.sepConj (Lends.pointsTo64 a w) (lends_words64 _ ws)

/-- **Owned bytes become their read-only image, for good.** A corollary of the rule library's `Lend.core`
(clause (1) at `X := Lent ∗ Q`): what a function has written and will not write again may be handed on as the
read-only view of the same bytes. -/
theorem sat_freeze {Own Lent Q R : SepProp} {m : Mem 64} (hl : Lends Own Lent)
    (h : m ⊨ (Own ∗ Q) ∗ R) : m ⊨ (Lent ∗ Q) ∗ R := by
  obtain ⟨R'', hstart, hback, -⟩ := Lend.core hl h
  exact hback m (Lent ∗ Q) hstart

/-- `sat_freeze` with no second part. -/
theorem sat_freeze' {Own Lent R : SepProp} {m : Mem 64} (hl : Lends Own Lent)
    (h : m ⊨ Own ∗ R) : m ⊨ Lent ∗ R := by
  have h1 : m ⊨ (Own ∗ emp) ∗ R := by rw [sepConj_emp]; exact h
  have h2 := sat_freeze hl h1
  rwa [sepConj_emp] at h2

section Regions

variable [XHost] (T : TierI) (c : Nat)

/-! ## What holds at every cut -/

/-- The records the function gets and hands back unchanged (`nfSig.xcells`). -/
abbrev XC (x : IArgs T NFA) : SepProp :=
  NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗ KeyPRO x.a.K x.a.key x.a.nPc ∗ GrpRO x.a.G x.a.grp

def Common (nd f : Nat) (x : IArgs T NFA) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
    x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ fuelTop ∧ KAcc T.V x.S x.B x.x ∧
    IbRoomAcc x.S x.rt x.rl ∧ NsAcc x.a.C ∧ NsRoomOK x.a.ns x.rt ∧ x.a.hi < 2 ^ 32 ∧
    (∀ g ∈ x.a.grp, LiveE x.σ.store g.2) ∧ x.σ.store.WF ∧
    (∀ d ∈ x.a.key.ds, LiveE x.σ.store d) ∧ (x.σ.store.viewLs? x.a.key.lvls).isSome ∧
    (∀ g ∈ x.a.grp, ∃ v, x.σ.store.node? g.1 = some (.n v)) ∧
    32 * (x.a.prog.length + x.a.grp.length) + 8 < 2 ^ 64 ∧
    Replace.FvMapOK x.σ.store (.holeImg x.a.ctx x.a.prog x.a.prog.length) ∧ Leaf.LiveL x.σ.store x.a.ctx.sort ∧
    0 < x.rb.toNat ∧ x.a.fuel ≤ f ∧ x.a.fuel < 2 ^ 64 ∧
    (∀ g ∈ x.a.grp, (x.σ.store.decodeN g.1).isSome) ∧ (x.σ.store.decodeLs x.a.key.lvls).isSome

/-- The registers of a cut after the entry: the frame, `rbx` the NCTX, `r13` the KEY. -/
def Regs (x : IArgs T NFA) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 232#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rbx.toBitVec = x.a.C ∧
    s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 232#64 ∧ s.regs.r13.toBitVec = x.a.K

/-- The model state reached at a cut: its image, the store grew, the fuel did not rise, the room grew. -/
def Reached (x : IArgs T NFA) (σj : RState) (xj : KImg T.V) (φj : Nat) (rtj : BitVec 64) : Prop :=
  KRep T.V x.fe xj σj ∧ IGeom T x.x xj ∧ KAcc T.V x.S x.B xj ∧ x.σ.store.Ext σj.store ∧ φj ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σj.store x.x.img xj.img ∧
    x.rt.toNat ≤ rtj.toNat ∧ IbRoomOK x.rb rtj x.rl

def FrameF (ra : Int64) (t : MachineData) (b : BitVec 64) (w : List (BitVec 64)) : SepProp :=
  ((b + 232#64) ↦₆₄ ra.toBitVec) ∗ ((b + 224#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 216#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 208#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 200#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 72#64) 128 ∗ (b ↦₆₄* w)

def CopySeg (P2 : BitVec 64) (pw : List (BitVec 64)) (n g j : Nat) : SepProp :=
  (P2 ↦₆₄ BitVec.ofNat 64 (n + g)) ∗ ((P2 + 8#64) ↦₆₄* pw.take (j / 8)) ∗
    memRegion (P2 + 8#64 + BitVec.ofNat 64 j) (32 * (n + g) - j)

def PartSeg (P2 : BitVec 64) (prog nhs : List NestHole) (g : Nat) : SepProp :=
  ⌜RdOK P2 8⌝ ∗ (P2 ↦₆₄ᵣ BitVec.ofNat 64 (prog.length + g)) ∗ HolesNRO (P2 + 8#64) (prog ++ nhs) ∗
    memRegion (P2 + 8#64 + BitVec.ofNat 64 (32 * (prog.length + nhs.length))) (32 * (g - nhs.length))

def HolesOut (A : BitVec 64) (g : Nat) (fvs : List Handle) : SepProp :=
  X86WP.Heap.pointsToWords32 A (fvs.map (BitVec.ofNat 32)) ∗
    memRegion (A + BitVec.ofNat 64 (4 * fvs.length)) (round8 (4 * g) - 4 * fvs.length)

def CtsROL (Loc : BitVec 64 → List Handle → Prop) (X : BitVec 64) (cs : List (CValH × Nat)) : SepProp :=
  ⌜cs.length < 2 ^ 64 ∧ RdOK X 8 ∧ 24 * cs.length + 8 < 2 ^ 64⌝ ∗ (X ↦₆₄ᵣ BitVec.ofNat 64 cs.length) ∗
    CsRO (X + 8#64) cs Loc

/-- A CS array with its lists placed is one with nothing said about them. -/
theorem csRO_forget (C : BitVec 64) (cs : List (CValH × Nat)) (Loc : BitVec 64 → List Handle → Prop) :
    CsRO C cs Loc ⊢ CsRO C cs := by
  unfold CsRO
  refine sepExists_elim fun cw => entails_trans ?_ (sepExists_intro cw)
  refine pure_elim fun ⟨h1, _, h3⟩ => pure_intro ⟨h1, ?_, h3⟩
  intro _ _
  trivial

theorem holes_facts_nil {V : ConLecheX86.F2.Prove.F7.KView} {σj : RState} {xj : KImg V} {e : _} {cs : List (CValH × Nat)}
    (hcty : ∀ c ∈ cs, LiveE σj.store c.1.type) (henv : xj.env = e) :
    (∀ v ∈ ([] : List Handle), LiveE σj.store v) ∧ (∀ c ∈ cs, LiveE σj.store c.1.type) ∧ xj.env = e :=
  ⟨(fun _ h => nomatch h), hcty, henv⟩

theorem holes_facts_step {V : ConLecheX86.F2.Prove.F7.KView} {σj σ2 : RState} {xj x2 : KImg V} {e : _} {fvs : List Handle}
    {cs : List (CValH × Nat)} {v : Handle}
    (h : (∀ u ∈ fvs, LiveE σj.store u) ∧ (∀ c ∈ cs, LiveE σj.store c.1.type) ∧ xj.env = e)
    (hext : σj.store.Ext σ2.store) (hv : LiveE σ2.store v) (hgeo : KGeom V xj x2) :
    (∀ u ∈ fvs ++ [v], LiveE σ2.store u) ∧ (∀ c ∈ cs, LiveE σ2.store c.1.type) ∧ x2.env = e := by
  obtain ⟨hfvL, hcty, henv⟩ := h
  refine ⟨fun u hu => ?_, fun c hc => (hcty c hc).ext hext, hgeo.2.2.1.trans henv⟩
  rcases List.mem_append.mp hu with hu | hu
  · exact (hfvL u hu).ext hext
  · rw [List.mem_singleton.mp hu]; exact hv

def FrlModel (x : IArgs T NFA) (i : Nat) (nhs : List NestHole) (σj : RState) : Prop :=
  (do
    @familyKeyChecksF2 RState T.I x.a.mode x.fe x.a.hi x.a.key.lvls x.a.key.ds (x.a.grp.map (fun p : Handle × Handle => p.1))
    (x.a.grp.take i).mapM (fun (c, ty) => do
      let (bs, _) ← @piBinders RState T.I coreWalkFuel ty
      pure ({ key := ⟨c, x.a.key.lvls, x.a.key.ds⟩, base := x.a.hi, nIdx := bs.length } : NestHole))) x.σ =
    .ok (nhs, σj)

def HolesModel (x : IArgs T NFA) (i : Nat) (nhs : List NestHole) (cs : List (CValH × Nat))
    (fvs : List Handle) (σj : RState) : Prop :=
  (do
    @familyKeyChecksF2 RState T.I x.a.mode x.fe x.a.hi x.a.key.lvls x.a.key.ds (x.a.grp.map (fun p : Handle × Handle => p.1))
    let fr ← x.a.grp.mapM (fun (c, ty) => do
      let (bs, _) ← @piBinders RState T.I coreWalkFuel ty
      pure ({ key := ⟨c, x.a.key.lvls, x.a.key.ds⟩, base := x.a.hi, nIdx := bs.length } : NestHole))
    let ctors ← @nestGroupCtors RState T.I x.fe x.a.nPc (x.a.grp.map (fun p : Handle × Handle => p.1)) []
    let hs ← (x.a.grp.zipIdx.take i).mapM
      (fun q : (Handle × Handle) × Nat => @internFVarEF2 RState T.I (x.a.hi + q.2) q.1.2)
    pure (fr, ctors, hs)) x.σ = .ok ((nhs, cs, fvs), σj)

/-- The cuts of `ib_nest_frame`: the entry and the four loop heads. The payload of a loop cut is the index, the
model state reached, the image, the fuel word, the room's top, and the nine slots' words. -/
inductive Cut (V : ConLecheX86.F2.Prove.F7.KView) where
  | entry
  | names (i : Nat) (ws : List (BitVec 32)) (rtj : BitVec 64) (w : List (BitVec 64))
  | copy (j : Nat) (σj : RState) (xj : KImg V) (φj : Nat) (rtj : BitVec 64) (w : List (BitVec 64))
    (pw : List (BitVec 64))
  | frl (i : Nat) (σj : RState) (xj : KImg V) (φj : Nat) (rtj : BitVec 64) (w : List (BitVec 64))
    (nhs : List NestHole)
  | holes (i : Nat) (σj : RState) (xj : KImg V) (φj : Nat) (rtj : BitVec 64) (w : List (BitVec 64))
    (fvs : List Handle) (nhs : List NestHole) (cs : List (CValH × Nat))

/-- The label of each cut. -/
def Cut.lab : Cut T.V → String
  | .entry => "ib_nest_frame"
  | .names .. => "ib_nest_frame__names"
  | .copy .. => "ib_nest_frame__copy"
  | .frl .. => "ib_nest_frame__frl"
  | .holes .. => "ib_nest_frame__holes"

/-- The measure: the entry above everything, then the loops in the text's order, each counting down its own
index; a region reaches a cut with a smaller measure. -/
def Cut.meas (x : IArgs T NFA) : Cut T.V → MachineData → Nat
  | .entry => fun _ => 2 ^ 68
  | .names i .. => fun _ => 2 ^ 67 - i
  | .copy j .. => fun _ => 2 ^ 66 - j
  | .frl i .. => fun _ => 2 ^ 65 + (x.a.grp.length - i)
  | .holes i .. => fun _ => x.a.grp.length - i

/-- The names list the function makes in the room: `|grp|` u32 cells at the room's top when it was called,
with the padding `ib_alloc` rounded up to a multiple of 8 beside them. -/
def NamesOut (rt : BitVec 64) (g : Nat) (ws : List (BitVec 32)) : SepProp :=
  X86WP.Heap.pointsToWords32 rt ws ∗
    memRegion (rt + BitVec.ofNat 64 (4 * g)) (round8 (4 * g) - 4 * g)

def cuts (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd f : Nat) (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T.V) where
  lab := Cut.lab T
  meas := Cut.meas T x
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (nfCf T nd f).args x s ∧ (nfCf T nd f).acc x s
    | .names i ws rtj w => fun s => Regs T x t s ∧ Common T nd f x t ∧ w.length = 9 ∧
        s.regs.rdx.toBitVec.toNat = i ∧ i ≤ x.a.grp.length ∧
        x.rt.toNat + round8 (4 * x.a.grp.length) = rtj.toNat ∧
        s.regs.rcx.toBitVec.toNat = x.a.grp.length ∧
        s.regs.rsi.toBitVec = x.a.G + 8#64 + BitVec.ofNat 64 (8 * i) ∧
        s.regs.rax.toBitVec = x.rt ∧ ws.length = x.a.grp.length ∧
        ws.take i = ((x.a.grp.map (·.1)).take i).map (BitVec.ofNat 32) ∧
        w.getD 0 0#64 = BitVec.ofNat 64 x.a.fuel ∧ w.getD 1 0#64 = x.a.P ∧
        w.getD 2 0#64 = BitVec.ofNat 64 x.a.hi ∧ w.getD 3 0#64 = x.a.G ∧ w.getD 4 0#64 = x.rt ∧
        Reached T x x.σ x.x x.φ rtj
    | .copy j σj xj φj rtj w pw => fun s => Regs T x t s ∧ Common T nd f x t ∧ w.length = 9 ∧
        Reached T x σj xj φj rtj ∧ j % 8 = 0 ∧ j ≤ 32 * x.a.prog.length ∧
        s.regs.rdx.toBitVec.toNat = j ∧ s.regs.rcx.toBitVec.toNat = 32 * x.a.prog.length ∧
        s.regs.rsi.toBitVec = x.a.P ∧ s.regs.rax.toBitVec = w.getD 5 0#64 ∧
        w.getD 0 0#64 = BitVec.ofNat 64 x.a.fuel ∧ w.getD 1 0#64 = x.a.P ∧
        w.getD 2 0#64 = BitVec.ofNat 64 x.a.hi ∧ w.getD 3 0#64 = x.a.G ∧ w.getD 4 0#64 = x.rt ∧
        32 * (x.a.prog.length + x.a.grp.length) + 8 < 2 ^ 64 ∧
        (w.getD 5 0#64).toNat + (8 + 32 * (x.a.prog.length + x.a.grp.length)) ≤ rtj.toNat ∧
        x.rt.toNat ≤ (w.getD 5 0#64).toNat ∧
        pw.length = 4 * x.a.prog.length ∧
        @familyKeyChecksF2 RState T.I x.a.mode x.fe x.a.hi x.a.key.lvls x.a.key.ds (x.a.grp.map (·.1)) x.σ =
          .ok ((), σj) ∧
        xj.env = x.x.env
    | .frl i σj xj φj rtj w nhs => fun s => Regs T x t s ∧ Common T nd f x t ∧ w.length = 9 ∧
        Reached T x σj xj φj rtj ∧ i ≤ x.a.grp.length ∧ nhs.length = i ∧
        FrlModel T x i nhs σj ∧
        (w.getD 8 0#64).toNat = x.a.grp.length - i ∧
        w.getD 7 0#64 = x.a.G + 8#64 + BitVec.ofNat 64 (8 * i) ∧
        s.regs.r12.toBitVec = w.getD 5 0#64 + BitVec.ofNat 64 (8 + 32 * (x.a.prog.length + i)) ∧
        w.getD 0 0#64 = BitVec.ofNat 64 x.a.fuel ∧ w.getD 1 0#64 = x.a.P ∧
        w.getD 2 0#64 = BitVec.ofNat 64 x.a.hi ∧ w.getD 3 0#64 = x.a.G ∧ w.getD 4 0#64 = x.rt ∧
        32 * (x.a.prog.length + x.a.grp.length) + 8 < 2 ^ 64 ∧
        (w.getD 5 0#64).toNat + (8 + 32 * (x.a.prog.length + x.a.grp.length)) ≤ rtj.toNat ∧
        x.rt.toNat ≤ (w.getD 5 0#64).toNat ∧
        xj.env = x.x.env
    | .holes i σj xj φj rtj w fvs nhs cs => fun s => Regs T x t s ∧ Common T nd f x t ∧ w.length = 9 ∧
        Reached T x σj xj φj rtj ∧ i ≤ x.a.grp.length ∧ fvs.length = i ∧
        s.regs.r12.toBitVec.toNat = i ∧ nhs.length = x.a.grp.length ∧
        HolesModel T x i nhs cs fvs σj ∧
        w.getD 8 0#64 = x.a.G + 8#64 + BitVec.ofNat 64 (8 * i) ∧
        w.getD 0 0#64 = BitVec.ofNat 64 x.a.fuel ∧ w.getD 1 0#64 = x.a.P ∧
        w.getD 2 0#64 = BitVec.ofNat 64 x.a.hi ∧ w.getD 3 0#64 = x.a.G ∧ w.getD 4 0#64 = x.rt ∧
        32 * (x.a.prog.length + x.a.grp.length) + 8 < 2 ^ 64 ∧
        (w.getD 5 0#64).toNat + (8 + 32 * (x.a.prog.length + x.a.grp.length)) ≤ rtj.toNat ∧
        x.rt.toNat ≤ (w.getD 7 0#64).toNat ∧
          (w.getD 7 0#64).toNat + round8 (4 * x.a.grp.length) ≤ rtj.toNat ∧
        x.rt.toNat ≤ (w.getD 5 0#64).toNat ∧
          (w.getD 5 0#64).toNat + (8 + 32 * (x.a.prog.length + x.a.grp.length)) ≤ (w.getD 7 0#64).toNat ∧
        (∀ v ∈ fvs, LiveE σj.store v) ∧ (∀ c ∈ cs, LiveE σj.store c.1.type) ∧ xj.env = x.x.env
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((nfCf T nd f).pre x t.noMem ∗ R))
    | .names _ ws rtj w => fun s => SepProp.Satisfies (FrameF ra t s.regs.rbp.toBitVec w ∗
        ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗ IbRoom x.S x.rb rtj x.rl ∗
          (XC T x ∗ NsCells x.a.C x.a.ns) ∗ NamesOut x.rt x.a.grp.length ws ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .copy j _ xj φj rtj w pw => fun s => SepProp.Satisfies (FrameF ra t s.regs.rbp.toBitVec w ∗
        ((KCells T.V x.S x.B xj ∗ KnotWords x.S x.lim φj false ∗ IbRoom x.S x.rb rtj x.rl ∗
          (XC T x ∗ NsCells x.a.C x.a.ns) ∗ ((x.a.P + 8#64) ↦₆₄ᵣ* pw) ∗
          CopySeg (w.getD 5 0#64) pw x.a.prog.length x.a.grp.length j ∗
          HsRO x.rt (x.a.grp.map (·.1)) ∗
          RoomBytes x.rt ((w.getD 5 0#64).toNat - x.rt.toNat) ∗
          RoomBytes (w.getD 5 0#64 + BitVec.ofNat 64 (8 + 32 * (x.a.prog.length + x.a.grp.length)))
            (rtj.toNat - (w.getD 5 0#64 + BitVec.ofNat 64 (8 + 32 * (x.a.prog.length + x.a.grp.length))).toNat) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .frl _ _ xj φj rtj w nhs => fun s => SepProp.Satisfies (FrameF ra t s.regs.rbp.toBitVec w ∗
        ((KCells T.V x.S x.B xj ∗ KnotWords x.S x.lim φj false ∗ IbRoom x.S x.rb rtj x.rl ∗
          (XC T x ∗ NsCells x.a.C x.a.ns) ∗
          PartSeg (w.getD 5 0#64) x.a.prog nhs x.a.grp.length ∗
          HsRO x.rt (x.a.grp.map (·.1)) ∗
          RoomBytes x.rt ((w.getD 5 0#64).toNat - x.rt.toNat) ∗
          RoomBytes (w.getD 5 0#64 + BitVec.ofNat 64 (8 + 32 * (x.a.prog.length + x.a.grp.length)))
            (rtj.toNat - (w.getD 5 0#64 + BitVec.ofNat 64 (8 + 32 * (x.a.prog.length + x.a.grp.length))).toNat) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .holes _ _ xj φj rtj w fvs nhs cs => fun s => SepProp.Satisfies (FrameF ra t s.regs.rbp.toBitVec w ∗
        ((KCells T.V x.S x.B xj ∗ KnotWords x.S x.lim φj false ∗ IbRoom x.S x.rb rtj x.rl ∗
          (XC T x ∗ NsCells x.a.C x.a.ns) ∗
          ProgRO (w.getD 5 0#64) (x.a.prog ++ nhs) ∗ HsRO x.rt (x.a.grp.map (·.1)) ∗
          CtsROL (LpsEnv (EL.img x.x.env)) (w.getD 6 0#64) cs ∗ HolesOut (w.getD 7 0#64) x.a.grp.length fvs ∗
          RoomBytes x.rt ((w.getD 5 0#64).toNat - x.rt.toNat) ∗
          RoomBytes (w.getD 5 0#64 + BitVec.ofNat 64 (8 + 32 * (x.a.prog.length + x.a.grp.length)))
            ((w.getD 7 0#64).toNat -
              (w.getD 5 0#64 + BitVec.ofNat 64 (8 + 32 * (x.a.prog.length + x.a.grp.length))).toNat) ∗
          RoomBytes (w.getD 7 0#64 + BitVec.ofNat 64 (round8 (4 * x.a.grp.length)))
            (rtj.toNat - (w.getD 7 0#64 + BitVec.ofNat 64 (round8 (4 * x.a.grp.length))).toNat) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))

variable (nd f : Nat)

/-- The assertion AT THE GUARD: the stack area is still whole, because the frame's room is only known once
the guard's test has passed (`x.lim ≤ rsp` with `x.lo + cStackSlack ≤ x.lim`), and the group's record is still
closed. The return cell and the limit word the guard reads stand in front of it. -/
def GuardRest (x : IArgs T NFA) (R : SepProp) (rsp S : BitVec 64) : SepProp :=
  (FuelCell S x.φ ∗ TowerCell S false ∗ KCells T.V S x.B x.x ∗ IbRoom S x.rb x.rt x.rl ∗
    NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗ KeyPRO x.a.K x.a.key x.a.nPc ∗
    GrpRO x.a.G x.a.grp ∗ NsCells x.a.C x.a.ns ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)) ∗ R

/-- The entry's assertion APART from the group's record, once the guard has passed: the return cell, the
232-byte frame carved out of the contract's stack area, the knot words, the other three views the contract
hands in, and the caller's frame. The group's record stands in front of this one, so that `sat_grpRO` opens it
with the remainder inferred. -/
def EntryRest (x : IArgs T NFA) (R : SepProp) (ra : Int64) (rsp S : BitVec 64) : SepProp :=
  (rsp ↦₆₄ ra.toBitVec) ∗ ((S + 56#64) ↦₆₄ x.lim) ∗
    (FuelCell S x.φ ∗ TowerCell S false ∗ KCells T.V S x.B x.x ∗ IbRoom S x.rb x.rt x.rl ∗
      NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗ KeyPRO x.a.K x.a.key x.a.nPc ∗
      NsCells x.a.C x.a.ns ∗ memRegion (rsp - 232#64) 232 ∗
      memRegion x.lo ((rsp - 232#64).toNat - x.lo.toNat)) ∗ R

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 40000 in
/-- **The entry** (25 instructions): the stack guard, the prologue (four pushes and `subq $200`), the four
argument slots, the `hi < 2^32` test, the read of `GRP_N` and the call to `ib_alloc` for the names list. -/
theorem r_entry {k : Nat} (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (hk : XInfixAt fnIbNestFrame k)
    (hc : c + 240 ≤ cStackSlack)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T EL nd f x R ra t).Region ((nfCf T nd f).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal16, ⟨⟨⟨h14, h15, hregs, hrep, hφt, hlim, hneed, hroom⟩, hrb, hnsr⟩,
    hfuel⟩, ⟨hacc, hracc, hxacc, harea⟩⟩ := hpre
  obtain ⟨hdi, hsi, hdx, hcx, hr8, hr9, hlive⟩ := hregs
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  refine ConLecheX86.F2.Prove.F11.Leaf.CloseTele.wpS_ent
    (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      GuardRest T x R s.regs.rsp.toBitVec s.regs.r14.toBitVec) ?_ ?_
  · simp only [nfCf, restrictC, nfC, ibKWC, ibWC, nfSig, KnotWords, LimitCell, GuardRest]
    rw [show t.noMem.regs.rsp.toBitVec = s.regs.rsp.toBitVec from hrt, h14]
    xent
  simp only [GuardRest]
  xstep 3
  ·
    xend
    refine Or.inr ⟨⟨GiveUp.exhausted, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact hsaved.2.2.2.2.1
    · exact hsaved.2.2.2.2.2
    · exact hdf
    · exact hkept
    · exact ConLecheX86.F2.Prove.F11.Leaf.CloseTele.end_any hm (by xent)
  have hlt1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt1
  have h232 : x.lo.toNat + 232 ≤ s.regs.rsp.toBitVec.toNat := by
    have : cStackSlack = 331776 := rfl
    lia
  obtain ⟨hsr, hsw⟩ : StackAt 232 s.regs.rsp.toBitVec := harea.guard (by lia)
  refine ConLecheX86.F2.Prove.F11.Leaf.CloseTele.wpS_ent
    (P' := GrpRO x.a.G x.a.grp ∗ EntryRest T x R ra s.regs.rsp.toBitVec s.regs.r14.toBitVec) ?_ ?_
  · simp only [EntryRest]
    rw [area_split232 h232]
    xent
  refine wpS_conseq (M' := fun m => ∃ gw : List (BitVec 64), ∃ _ : GrpFacts x.a.G x.a.grp gw,
      SepProp.Satisfies (((x.a.G ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length) ∗
        ((x.a.G + 8#64) ↦₆₄ᵣ* gw)) ∗ EntryRest T x R ra s.regs.rsp.toBitVec s.regs.r14.toBitVec) m)
    (fun m hm => ?_) (wpS_exists fun gw => wpS_exists fun hgw => ?_)
  · obtain ⟨gw, hf, h2⟩ := sat_grpRO hm
    exact ⟨gw, hf, h2⟩
  simp only [EntryRest]
  xrun hk
  ·
    xend
    refine Or.inr ⟨⟨GiveUp.exhausted, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact hsaved.2.2.2.2.1
    · exact hsaved.2.2.2.2.2
    · exact hdf
    · exact hkept
    · exact ConLecheX86.F2.Prove.F11.Leaf.CloseTele.end_any hm (by xent)
  have hGzero : (x.a.G - x.a.G).toNat = 0 := by rw [BitVec.sub_self]; rfl
  have hGr : RdOK s.regs.r9.toBitVec 8 := by rw [hr9]; exact hgw.2.2.1.within (by lia)
  have hslack : cStackSlack = 331776 := rfl
  have h240 : x.lo.toNat + 240 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr2, hsw2⟩ : StackAt 240 s.regs.rsp.toBitVec := harea.guard h240
  have hsub : (s.regs.rsp.toBitVec - 232#64).toNat = s.regs.rsp.toBitVec.toNat - 232 := by
    have hr := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have harea8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 232#64).toNat := by lia
  rw [← hr9]
  xstep 2
  refine X86WP.wpS_callHe (x := (⟨x.rb, x.rt, x.rl⟩ : AllocArgs)) (F := ?F1) ?htgt hal (by lia) ?hmem
    ?hal0 hdf hroom ?hret ?hend ?hacc ?hstk
  case htgt => xtgt
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 232#64 - 8)
    rw [show s.regs.rsp.toBitVec - 232#64 - 8 = s.regs.rsp.toBitVec - 240#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact ⟨hsr2.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw2.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hmem =>
    simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, BitVec.sub_zero,
      memRegion_zero, emp_sepConj]
    rw [memRegion_split_below (lo := x.lo) (r := s.regs.rsp.toBitVec - 232#64) (n := 8) harea8]
    xent
  case hal0 =>
    show (s.regs.rsp.toBitVec - 232#64).toNat % 16 = 0
    rw [hsub]
    lia
  case hacc =>
    simpa only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14] using hracc
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hends ?_ ?_ ?_,
      ConLecheX86.F2.Prove.F11.Leaf.CloseTele.end_any hm' (by xent)⟩))
    · simpa only [callEntry, Reg64s.get64, Reg64s.set64] using hsaved.2.2.2.2.1
    · simpa only [callEntry, Reg64s.get64, Reg64s.set64] using hsaved.2.2.2.2.2
    · simpa only [callEntry, Reg64s.get64, Reg64s.set64] using hkept
  case hret =>
    intro s' hres
    obtain ⟨hrax, hrdi⟩ := hres
    simp only [ibAllocC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      BitVec.sub_zero, memRegion_zero, emp_sepConj] at hrax hrdi ⊢
    have hgl : 8 * (x.a.grp.length + 1) ≤ 2 ^ 64 := hgw.2.2.2
    have h4g : (BitVec.ofNat 64 x.a.grp.length <<< 2).toNat = 4 * x.a.grp.length := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      lia
    rw [h4g]
    rw [pure_mid_eq]
    refine wpS_pureL fun hrl => ?_
    rw [show (168 : Nat) = 40 + 128 from rfl,
      memRegion_split (s.regs.rsp.toBitVec - 200#64) 40 128 (by decide),
      show s.regs.rsp.toBitVec - 200#64 + BitVec.ofNat 64 40 = s.regs.rsp.toBitVec - 160#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    rw [show round8 (4 * x.a.grp.length) =
          4 * x.a.grp.length + (round8 (4 * x.a.grp.length) - 4 * x.a.grp.length) by
            unfold round8; lia,
      memRegion_split x.rt (4 * x.a.grp.length) _ (by unfold round8; lia)]
    refine ConLecheX86.F2.Prove.F11.Leaf.CloseTele.wpS_ent
      (P' := memRegion (s.regs.rsp.toBitVec - 200#64) 40 ∗ memRegion x.rt (4 * x.a.grp.length) ∗
        (memRegion (s.regs.rsp.toBitVec - 232#64 - 8) 8 ∗
          IbRoom s.regs.r14.toBitVec x.rb
            (x.rt + BitVec.ofNat 64 (4 * x.a.grp.length +
              (round8 (4 * x.a.grp.length) - 4 * x.a.grp.length))) x.rl ∗
          memRegion (x.rt + BitVec.ofNat 64 (4 * x.a.grp.length))
            (round8 (4 * x.a.grp.length) - 4 * x.a.grp.length) ∗
          (s.regs.rsp.toBitVec - 208#64) ↦₆₄ s.regs.r9.toBitVec ∗
          memRegion (s.regs.rsp.toBitVec - 160#64) 128 ∗
          (s.regs.rsp.toBitVec - 216#64) ↦₆₄ s.regs.rcx.toBitVec ∗
          (s.regs.rsp.toBitVec - 224#64) ↦₆₄ s.regs.rdx.toBitVec ∗
          (s.regs.rsp.toBitVec - 232#64) ↦₆₄ s.regs.rsi.toBitVec ∗
          (s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec ∗
          (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗
          (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
          (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗
          ((s.regs.r9.toBitVec ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length) ∗
            ((s.regs.r9.toBitVec + 8#64) ↦₆₄ᵣ* gw)) ∗
          s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
          (s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗
          (FuelCell s.regs.r14.toBitVec x.φ ∗ TowerCell s.regs.r14.toBitVec false ∗
            KCells T.V s.regs.r14.toBitVec x.B x.x ∗ NctxFix x.a.C x.a.ctx x.a.nh ∗
            ProgRO x.a.P x.a.prog ∗ KeyPRO x.a.K x.a.key x.a.nPc ∗ NsCells x.a.C x.a.ns ∗
            memRegion x.lo ((s.regs.rsp.toBitVec - 232#64).toNat - 8 - x.lo.toNat)) ∗ R)) ?_ ?_
    · xent
    refine wpS_wordsK (k := 5) rfl (by decide) fun sw hsw5 => ?_
    rw [sepConj_swap_left]
    refine wpS_words32K (k := x.a.grp.length) rfl (by lia) fun nw hnw => ?_
    obtain ⟨w4, w5, w6, w7, w8, rfl⟩ : ∃ a b c d e, sw = [a, b, c, d, e] := by
      match sw, hsw5 with
      | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
    have e40 : s.regs.rsp.toBitVec - 200#64 - (s.regs.rsp.toBitVec - 240#64) = 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hw4 : WrOK (s.regs.rsp.toBitVec - 200#64) 8 := hsw2.within (by rw [e40]; decide)
    have e32 : s.regs.rsp.toBitVec - 208#64 - (s.regs.rsp.toBitVec - 240#64) = 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hr3 : RdOK (s.regs.rsp.toBitVec - 208#64) 8 := hsr2.within (by rw [e32]; decide)
    simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
    xrun hk
    xcut (.names 0 nw
      (x.rt + BitVec.ofNat 64 (4 * x.a.grp.length +
        (round8 (4 * x.a.grp.length) - 4 * x.a.grp.length)))
      [s.regs.rsi.toBitVec, s.regs.rdx.toBitVec, s.regs.rcx.toBitVec, s.regs.r9.toBitVec,
        s'.regs.rax.toBitVec, w5, w6, w7, w8])
    case pre =>
      have hr14 : t.regs.r14 = s.regs.r14 := hsaved.2.2.2.2.1.symm
      have hr15 : t.regs.r15 = s.regs.r15 := hsaved.2.2.2.2.2.symm
      have hfl : x.a.fuel < 2 ^ 64 := by
        have := s.regs.rsi.toBitVec.isLt; lia
      have hgn : x.a.grp.length < 2 ^ 64 := by lia
      have hhi : x.a.hi < 2 ^ 32 := by
        rw [← hcx]; first | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | lia | assumption
      have hr8b : round8 (4 * x.a.grp.length) ≤ 8 * (x.a.grp.length + 1) := by
        unfold round8; lia
      have hnowrap : x.rt.toNat + round8 (4 * x.a.grp.length) < 2 ^ 64 := by
        have hlt := x.rl.isLt; have h1 := hrl.1; have hrti := x.rt.isLt
        unfold round8
        first
          | lia
          | (unfold IbRoomOK at hroom; lia)
          | (simp only [IbRoomOK] at hroom; lia)
          | (obtain ⟨_, _, _⟩ := hroom; lia)
          | (obtain ⟨_, _⟩ := hroom; lia)
      have hgnD : ∀ g ∈ x.a.grp, (x.σ.store.decodeN g.1).isSome := fun g hg => by
        obtain ⟨v, hv⟩ := hlive.2.2.2.1 g hg
        first
          | exact hrep.1.wf.decodes_node hv
          | exact ConLecheX86.Prove.F7.decodeN_of_node hrep.1.wf hv
      have hlvD : (x.σ.store.decodeLs x.a.key.lvls).isSome := by
        obtain ⟨hs, hv⟩ := Option.isSome_iff_exists.mp hlive.2.2.1
        exact ConLecheX86.Link.decodeLs_isSome_of_view hrep.1.wf hv
      have hCom : Common T nd f x t := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hlive.2.2.2.2.2.1, hlive.2.2.2.2.2.2, hrb, hfuel, hfl, hgnD, hlvD⟩ <;>
          (try simp only [hr14, hr15, hrt]) <;>
          first
            | assumption
            | exact h14 | exact h15 | exact hal16 | exact harea | exact hlt1 | exact hlim
            | exact hφt | exact hacc | exact hracc | exact hnsr | exact hhi
            | exact hlive.1 | exact hlive.2.1 | exact hlive.2.2.1 | exact hlive.2.2.2.1
            | exact hlive.2.2.2.2 | exact hlive.2.2.2.2.1
            | (obtain ⟨hph, hgg⟩ := hlive.2.2.2.2.1; lia)
            | exact hxacc.1 | exact hxacc.2.1 | exact hxacc.2.2.1 | exact hxacc.2.2.2.1
            | exact hrep.1.wf
            | exact hrep.1 | exact hrep.2.1
            | exact hneed | exact hxacc
            | (simp only [nfSig] at hneed ⊢; lia)
            | lia
      refine ⟨⟨?_, ?_, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdi, ?_, hr8⟩, hCom, rfl, trivial,
        Nat.zero_le _, ?_, ?_, ?_, hrax, hnw, rfl, ?_, hdx, ?_, hr9, hrax, ?_⟩
      · rw [hrt]
      · first | exact hdf | rfl | simp [hdf]
      · rw [hrt]
      · have h1 := hnowrap
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold round8 at h1 ⊢
        lia
      · simp only [BitVec.toNat_ofNat]; lia
      · rw [hr9]
      · show s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.fuel
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, ← hsi]
        have := s.regs.rsi.toBitVec.isLt; lia
      · show s.regs.rcx.toBitVec = BitVec.ofNat 64 x.a.hi
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, ← hcx]
        have := s.regs.rcx.toBitVec.isLt; lia
      · refine ⟨hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hacc, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, ?_, ?_⟩
        · have h1 := hnowrap
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          unfold round8 at h1 ⊢
          lia
        · refine ⟨?_, ?_, ?_, hroom.al_lim⟩ <;>
            (have h1 := hrl.1; have hlt := x.rl.isLt; have h2 := hnowrap
             have hb1 := hroom.le1; have hb2 := hroom.le2
             have ha1 := hroom.al_top; have ha2 := hroom.al_lim
             simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
             unfold round8 at h2 ⊢
             lia)
    case mem =>
      rw [hr9, hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1] at hm
      have hcell : m ⊨ ((x.a.G ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length) ∗ ((x.a.G + 8#64) ↦₆₄ᵣ* gw)) ∗
          (FrameF ra t (s.regs.rsp.toBitVec - 232#64)
              [s.regs.rsi.toBitVec, s.regs.rdx.toBitVec, s.regs.rcx.toBitVec, x.a.G,
                s'.regs.rax.toBitVec, w5, w6, w7, w8] ∗
            (KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗
              IbRoom x.S x.rb (x.rt + BitVec.ofNat 64 (4 * x.a.grp.length +
                (round8 (4 * x.a.grp.length) - 4 * x.a.grp.length))) x.rl ∗
              ((NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗
                KeyPRO x.a.K x.a.key x.a.nPc) ∗ NsCells x.a.C x.a.ns) ∗
              NamesOut x.rt x.a.grp.length nw ∗
              memRegion x.lo ((s.regs.rsp.toBitVec - 232#64).toNat - x.lo.toNat)) ∗ R) := by
        rw [← h14, memRegion_split_below (lo := x.lo) (r := s.regs.rsp.toBitVec - 232#64) (n := 8) harea8]
        simp only [FrameF, KnotWords, LimitCell, NamesOut, pointsToWords64_cons, pointsToWords64_nil,
          sepConj_emp]
        rw [show s.regs.rsp.toBitVec - 232#64 + 232#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 232#64 + 224#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 232#64 + 216#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 232#64 + 208#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 232#64 + 200#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 232#64 + 72#64 = s.regs.rsp.toBitVec - 160#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 232#64 - 8#64 = s.regs.rsp.toBitVec - 240#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 232#64 + 8#64 = s.regs.rsp.toBitVec - 224#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 224#64 + 8#64 = s.regs.rsp.toBitVec - 216#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 216#64 + 8#64 = s.regs.rsp.toBitVec - 208#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 208#64 + 8#64 = s.regs.rsp.toBitVec - 200#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 200#64 + 8#64 = s.regs.rsp.toBitVec - 192#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 192#64 + 8#64 = s.regs.rsp.toBitVec - 184#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 184#64 + 8#64 = s.regs.rsp.toBitVec - 176#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 176#64 + 8#64 = s.regs.rsp.toBitVec - 168#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xsep hm
      have hclosed := SepProp.Satisfies.mono (sepConj_mono_left (grpRO_close hgw)) hcell
      rw [hr9]
      simp only [FrameF, XC, KnotWords, LimitCell, NamesOut, pointsToWords64_cons, pointsToWords64_nil,
        sepConj_emp] at hclosed ⊢
      simp only [show s.regs.rsp.toBitVec - 232#64 + 232#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 232#64 + 224#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 232#64 + 216#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 232#64 + 208#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 232#64 + 200#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 232#64 + 72#64 = s.regs.rsp.toBitVec - 160#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 232#64 + 8#64 = s.regs.rsp.toBitVec - 224#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 224#64 + 8#64 = s.regs.rsp.toBitVec - 216#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 216#64 + 8#64 = s.regs.rsp.toBitVec - 208#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 208#64 + 8#64 = s.regs.rsp.toBitVec - 200#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 200#64 + 8#64 = s.regs.rsp.toBitVec - 192#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 192#64 + 8#64 = s.regs.rsp.toBitVec - 184#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 184#64 + 8#64 = s.regs.rsp.toBitVec - 176#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 176#64 + 8#64 = s.regs.rsp.toBitVec - 168#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hclosed ⊢
      xsep hclosed
    all_goals simp only [Cut.meas]; lia

end Regions

theorem lpsEnv_f2_rec : ConLecheX86.F2.Prove.F11.Nest.LpsEnv = ConLecheX86.Prove.F11.Nest.LpsEnv := rfl

end ConLecheX86.F2.Prove.F11.Nest.Frame
