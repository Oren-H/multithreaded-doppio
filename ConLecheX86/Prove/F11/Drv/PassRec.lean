import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.Prove.F11.StreamRec
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.Drv.Shape
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.M1.LinkBase
import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.Drv.ROCoh

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv

variable [XHost]

/-- `n` bytes at `a` lie in `[r1, r2)`. -/
def InSpan (r1 r2 a : BitVec 64) (n : Nat) : Prop := r1.toNat ≤ a.toNat ∧ a.toNat + n ≤ r2.toNat

def ShapeRd (R : RO) (b : Blk) (a : BitVec 64) (p : BlockShape) : Prop :=
  ∃ hdr mw cw, Drv.ShapeIn R a p hdr mw cw ∧ G2.ShapeHdr R b p hdr ∧
    (∃ rs, InRO R (shRecs hdr) rs ∧ RsTgt p rs) ∧
    p.noRules = ((lo32 hdr 3).getLsbD 2 && !(lo32 hdr 3).getLsbD 0) ∧
    ∀ j (hj : j < p.recs.length), ∃ e, InRO R (shRecs hdr + BitVec.ofNat 64 (48 * j)) e ∧ e.length = rsWords ∧
      RsNRules p.recs[j] e ∧ RsIsK p.recs[j] e

/-- **The store facts the tail's callees ask of the pass's answer `q`**: the classes' inductive names NAME nodes (`ib_block_flags_check`'s
`Stat`), the result sort a level that decodes (`Stat`), every recursor live (`RcLive`, `ib_stream_recs_check`).
`ib_gen_rec_check`'s needs are not in it (its form is not stated). -/
def TailStore : PassLive := fun st q =>
  (∀ M ∈ q.cls, ∃ v, st.node? M.ind = some (.n v)) ∧ (st.decodeL q.p.resSort).isSome ∧
    ∀ rc ∈ q.p.recs, RcLive st rc

def PassGen (R : RO) (R32 : Dgen.RO32) (b : Blk) (E : ConLecheX86.Prove.Env.EnvImg) (p1 : BitVec 64) (q : BlockPass) (lv : Handle)
    (block : List CInfoH) (rd prm L ntbl : BitVec 64) (as : List (BitVec 64)) : Prop :=
  (∃ hdr mw cw rw, Dgen.GShape R b p1 q.p lv block hdr mw cw rw) ∧ Dgen.GRd R R32 b E rd q.rd q.cls ∧
    Dgen.U32In R32 prm q.params ∧ Dgen.GTbl R R32 L as q.tbl ∧
    q.params.length = q.p.nP ∧ ntbl = BitVec.ofNat 64 q.tbl.length ∧
    q.tbl.length < 2 ^ 32 ∧ q.cls.length < 2 ^ 32 ∧ q.p.nP + q.rd.slots.length < 2 ^ 32 ∧
    q.p.nP + q.p.k < 2 ^ 32 ∧ G4T.ClassesCtors.IhRange q.rd q.cls.length ∧
    q.rd.recCls.length = q.p.recs.length ∧ (∀ c ∈ q.rd.recCls, c < q.cls.length) ∧
    (∀ c ∈ q.rd.recCls, ∀ M, q.cls[c]? = some M → q.p.nP + q.rd.slots.length + M.nIdx + 1 < 2 ^ 32) ∧
    (∀ m ∈ q.p.members, ∀ c ∈ m.ctors, q.p.nP + q.rd.slots.length + 2 * c.2 < 2 ^ 32) ∧
    ∀ M ∈ q.cls, ∀ c ∈ M.ctors, q.p.nP + q.rd.slots.length + 2 * c.2 < 2 ^ 32

def PassRecF (FA : FlagsView) : PassViewB := fun R b block pp q r1 r2 =>
  ∃∗ p1 : BitVec 64, ∃∗ rd : BitVec 64, ∃∗ prm : BitVec 64, ∃∗ L : BitVec 64, ∃∗ ntbl : BitVec 64,
  ∃∗ kflat : BitVec 64, ∃∗ C : BitVec 64, ∃∗ Rn : RO, ∃∗ Rn32 : Dgen.RO32, ∃∗ as : List (BitVec 64),
  ∃∗ lv : Handle, ∃∗ E : ConLecheX86.Prove.Env.EnvImg,
    ⌜InSpan r1 r2 pp 56 ∧ ROAcc Rn ∧ Dgen.ROAcc32 Rn32 ∧
      ShapeRd (Rn ++ R) b p1 q.p ∧ FA (Rn ++ R) p1 q.p ∧ BlockFlagsCheck.RdMsIn (Rn ++ R) rd q.cls ∧
      PassGen (Rn ++ R) Rn32 b E p1 q lv block rd prm L ntbl as ∧
      kflat = (if nestKindsFlat q.kinds then 1#64 else 0#64)⌝ ∗
    (pp ↦₆₄* [p1, rd, prm, L, ntbl, kflat, C]) ∗ ROCells Rn ∗ Dgen.ROCells32 Rn32 ∗ anyHeap

/-- `PassRecF` at the trivial `FA`. -/
abbrev PassRec : PassViewB := PassRecF (fun _ _ _ => True)

/-- **What the pass needs of the entry SHAPE**: the readers' view and
every recursor live, and `FA` (`PassPS`). -/
def PassPS0 : PassShape := fun st R b pa p => ShapeRd R b pa p ∧ ∀ rc ∈ p.recs, RcLive st rc

def PassNames (st : Store) (p : BlockShape) : Prop :=
  (∀ rc ∈ p.recs, G2.CVLiveN st rc.cvR ∧ ∀ r ∈ rc.rules, Leaf.LiveNm st r.ctor) ∧ Leaf.LiveNm st p.elim

def PassPSG : PassShapeB := fun st R b block pa p =>
  PassPS0 st R b pa p ∧
    (∃ lv hdr mw cw rw, Dgen.GShape R b pa p lv block hdr mw cw rw ∧ G4T.ParamLvlsAt st p.lps lv) ∧
    PassNames st p

def ShNIdxRoom (p : BlockShape) : Prop := ∀ ms ∈ p.members, ∃ D, ms.nIdx ≤ D ∧ 3 * D < 2 ^ 32

def ShKRoom (p : BlockShape) : Prop := p.members.length < 2 ^ 16

def PassPS (FA : FlagsView) : PassShapeB := fun st R b block pa p =>
  PassPSG st R b block pa p ∧ FA R pa p ∧ ShNIdxRoom p ∧ ShKRoom p

def FACopy (FA : FlagsView) : Prop :=
  ∀ (R R' : RO) (b : Blk) (pa a1 : BitVec 64) (p0 : BlockShape) (hdr0 hdr1 : List (BitVec 64)) (s : Handle)
    (ip : Bool), (∀ c ∈ R, c ∈ R') → ROCoh R → ShapeRd R b pa p0 → InRO R pa hdr0 → hdr0.length = 9 → InRO R' a1 hdr1 →
    hdr1.length = 9 → (∀ j, j ≠ 2 → j ≠ 3 → hdr1.getD j 0#64 = hdr0.getD j 0#64) → lo32 hdr1 2 = lo32 hdr0 2 →
    (hi32 hdr1 2).toNat = s → hi32 hdr1 3 = hi32 hdr0 3 → (lo32 hdr1 3).getLsbD 1 = ip →
    (∀ i, i ≠ 1 → (lo32 hdr1 3).getLsbD i = (lo32 hdr0 3).getLsbD i) →
    FA R pa p0 → FA R' a1 { p0 with resSort := s, isProp := ip }

/-! ## Store monotonicity -/

theorem TailStore.ext {st st' : Store} (hx : st.Ext st') {q : BlockPass} (h : TailStore st q) : TailStore st' q := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun M hM => ?_, ?_, fun rc hrc => ?_⟩
  · obtain ⟨v, hv⟩ := h1 M hM
    exact ⟨v, hx.node? hv⟩
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h2
    rw [ConLecheX86.Link.decodeL_ext hx hu]; rfl
  · obtain ⟨ht, hr⟩ := h3 rc hrc
    exact ⟨F7.LiveE.ext hx ht, fun r hr' => F7.LiveE.ext hx (hr r hr')⟩

theorem PassPS0.ext {st st' : Store} (hx : st.Ext st') {R : RO} {b : Blk} {pa : BitVec 64} {p : BlockShape}
    (h : PassPS0 st R b pa p) : PassPS0 st' R b pa p :=
  ⟨h.1, fun rc hrc => ⟨F7.LiveE.ext hx (h.2 rc hrc).1, fun r hr => F7.LiveE.ext hx ((h.2 rc hrc).2 r hr)⟩⟩

omit [XHost] in
theorem PassNames.ext {st st' : Store} (hx : st.Ext st') {p : BlockShape} (h : PassNames st p) :
    PassNames st' p :=
  ⟨fun rc hrc => ⟨⟨(h.1 rc hrc).1.1.ext hx, (h.1 rc hrc).1.2.1.ext hx, fun n hn => ((h.1 rc hrc).1.2.2 n hn).ext hx⟩,
      fun r hr => ((h.1 rc hrc).2 r hr).ext hx⟩, h.2.ext hx⟩

theorem PassPSG.ext {st st' : Store} (hx : st.Ext st') {R : RO} {b : Blk} {block : List CInfoH} {pa : BitVec 64}
    {p : BlockShape} (h : PassPSG st R b block pa p) : PassPSG st' R b block pa p := by
  obtain ⟨h0, ⟨lv, hdr, mw, cw, rw, hG, us, hl, hus, hlv⟩, hnm⟩ := h
  exact ⟨PassPS0.ext hx h0, ⟨lv, hdr, mw, cw, rw, hG, us, hl, fun q hq => hx.node? (hus q hq), hx.node? hlv⟩,
    hnm.ext hx⟩

theorem PassPS.ext {FA : FlagsView} {st st' : Store} (hx : st.Ext st') {R : RO} {b : Blk} {block : List CInfoH}
    {pa : BitVec 64} {p : BlockShape} (h : PassPS FA st R b block pa p) : PassPS FA st' R b block pa p :=
  ⟨PassPSG.ext hx h.1, h.2⟩

end ConLecheX86.Prove.F11.Drv
