import ConLecheX86.F2.Prove.F11.Blk.TailZRun2
import ConLecheX86.F2.Prove.F11.Blk.TailSmall2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs RcLive RsTgt)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail

open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove
open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts presUpTo cvTs ctors recs names lps0 hA msA csA rsA nmA rt5 W Fx
  Frm Core presW HdrL MsUpTo NmUpTo MsNIdx RsUpTo CountsOK TlUpTo CpUpTo ClUpTo mSort mElim mRecs ipOf)

section ZRun

variable [XHost] (T : TierI) (nd : Nat)

theorem zExitSmallOf {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_read_block k) (hnd : 64 ≤ nd)
    (han : (mkNAnonT T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    {a : IArgs T RbA} (hrs : RunSpec T.I a.a.nPd a.a.block)
    {R : SepProp} {ra : Int64} {t s u : MachineData} {g : G T} {cv : CValH}
    {sv lvls z1 : Handle} {eq2 : Option Bool} {sg0 sg1 sg2 : RState}
    {groups : List (List (CValH × Nat))} {recsL : List RecShape} {cw : List (BitVec 64)}
    {post : MachineState → Prop}
    (hfx : TFx T nd a t s g)
    (hsp : u.regs.rsp = s.regs.rsp) (hbx : u.regs.rbx = s.regs.rbx)
    (h14 : u.regs.r14 = s.regs.r14) (h15 : u.regs.r15 = s.regs.r15)
    (hdf : u.df = false) (hkept : Kept s u)
    (hty0 : (cvTs a)[0]? = some cv) (hl : lps0 a = cv.levelParams)
    (hmsort : ∀ cv', (cvTs a)[0]? = some cv' →
      (@mSort RState T.I a.a.nPd (g.ns.headD 0) cv'.type) a.σ = .ok (sv, sg0))
    (hz1 : (@zeroLevelF2 RState T.I) sg0 = .ok (z1, sg1))
    (heq2 : (@lvlEq? RState T.I sv z1) sg1 = .ok (eq2, sg2))
    (hpl3 : (@paramLevelsMkF2 RState T.I (lps0 a)) sg2 = .ok (lvls, g.σ))
    (hgroups : (@blockGroups RState T.I (names a) lvls a.a.nPd a.a.nT
      ((ctors a).map fun c => (c.1, c.2.2))) g.σ = .ok (groups, g.σ))
    (hrecsL : (@mRecs RState T.I (names a) (recs a)) g.σ = .ok (recsL, g.σ))
    (hsort : (hi32 g.hdr 2).toNat = sv) (hlvlw : (hi32 g.hdr 3).toNat = lvls)
    (hsmall : ∀ r, (recs a)[0]? = some r →
      r.1.levelParams.length = 0 ∨ r.1.levelParams.drop 1 ≠ lps0 a ∨
        (r.1.levelParams.length ≠ 0 ∧ r.1.levelParams.headD 0 ∈ lps0 a))
    (hcsw : g.cs = (csA a ↦₆₄* cw) ∗
      memRegion (csA a + BitVec.ofNat 64 (8 * cw.length)) (24 * a.a.nC - 8 * cw.length))
    (hstands : ∀ e : Handle,
      Stands T a g.σ.store
        ⟨membersOf T a g.ns groups, recsL, a.a.nPd, e, sv, false, ipOf eq2, blockFlagsOf a.a.block⟩
        (hdrFin (g.hdr.set 2 (halves e sv)) (bitsOf false (ipOf eq2) (presUpTo a.a.block a.a.nT)))
        g.mw cw g.rw g.rt)
    (hmem : SepProp.Satisfies (TMem T nd a t ra R u.regs.rsp.toBitVec
      ((u.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (bitsOf false (ipOf eq2) false)) g) u.dmem)
    (hpost : ∀ st, Tgt T nd a R ra t st → post st) :
    Runs (Kraken.Labels.label! "ib_read_block__small") u post :=
  (small_runs T hk hnd han hrs
    (zPsmall T nd (zFxScratch T nd hfx hsp hbx h14 h15 hdf hkept) hty0 hsort hlvlw
      (zMRun T (a := a) (g := g) (hmsort cv hty0) hz1 heq2 (hl ▸ hpl3) hgroups hrecsL)
      (zSmallArm T hty0 hsmall) hcsw hstands)
    hmem).mono hpost

end ZRun

section ZExits

variable [XHost] (T : TierI) (nd : Nat)

/-- **Exit 1** (`rb27`, `je __small`): recursor 0 has NO level parameter, so the large test answers `none`. -/
theorem zExit1Nil {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_read_block k) (hnd : 64 ≤ nd)
    (han : (mkNAnonT T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    {a : IArgs T RbA} (hrs : RunSpec T.I a.a.nPd a.a.block)
    {R : SepProp} {ra : Int64} {t s u : MachineData} {g : G T} {cv : CValH}
    {sv lvls z1 : Handle} {eq2 : Option Bool} {sg0 sg1 sg2 : RState}
    {groups : List (List (CValH × Nat))} {recsL : List RecShape} {cw : List (BitVec 64)}
    {r0 : CValH × Nat × Nat × Bool × List RecRuleH} {post : MachineState → Prop}
    (hfx : TFx T nd a t s g)
    (hsp : u.regs.rsp = s.regs.rsp) (hbx : u.regs.rbx = s.regs.rbx)
    (h14 : u.regs.r14 = s.regs.r14) (h15 : u.regs.r15 = s.regs.r15)
    (hdf : u.df = false) (hkept : Kept s u)
    (hty0 : (cvTs a)[0]? = some cv) (hl : lps0 a = cv.levelParams)
    (hmsort : ∀ cv', (cvTs a)[0]? = some cv' →
      (@mSort RState T.I a.a.nPd (g.ns.headD 0) cv'.type) a.σ = .ok (sv, sg0))
    (hz1 : (@zeroLevelF2 RState T.I) sg0 = .ok (z1, sg1))
    (heq2 : (@lvlEq? RState T.I sv z1) sg1 = .ok (eq2, sg2))
    (hpl3 : (@paramLevelsMkF2 RState T.I (lps0 a)) sg2 = .ok (lvls, g.σ))
    (hgroups : (@blockGroups RState T.I (names a) lvls a.a.nPd a.a.nT
      ((ctors a).map fun c => (c.1, c.2.2))) g.σ = .ok (groups, g.σ))
    (hrecsL : (@mRecs RState T.I (names a) (recs a)) g.σ = .ok (recsL, g.σ))
    (hsort : (hi32 g.hdr 2).toNat = sv) (hlvlw : (hi32 g.hdr 3).toNat = lvls)
    (hr0 : (recs a)[0]? = some r0) (hnil : r0.1.levelParams.length = 0)
    (hcsw : g.cs = (csA a ↦₆₄* cw) ∗
      memRegion (csA a + BitVec.ofNat 64 (8 * cw.length)) (24 * a.a.nC - 8 * cw.length))
    (hstands : ∀ e : Handle,
      Stands T a g.σ.store
        ⟨membersOf T a g.ns groups, recsL, a.a.nPd, e, sv, false, ipOf eq2, blockFlagsOf a.a.block⟩
        (hdrFin (g.hdr.set 2 (halves e sv)) (bitsOf false (ipOf eq2) (presUpTo a.a.block a.a.nT)))
        g.mw cw g.rw g.rt)
    (hmem : SepProp.Satisfies (TMem T nd a t ra R u.regs.rsp.toBitVec
      ((u.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (bitsOf false (ipOf eq2) false)) g) u.dmem)
    (hpost : ∀ st, Tgt T nd a R ra t st → post st) :
    Runs (Kraken.Labels.label! "ib_read_block__small") u post :=
  zExitSmallOf T nd hk hnd han hrs hfx hsp hbx h14 h15 hdf hkept hty0 hl hmsort hz1 heq2 hpl3 hgroups
    hrecsL hsort hlvlw (atRec0 T hr0 (Or.inl hnil)) hcsw hstands hmem hpost

/-- **Exit 2** (`rb28`, `je __small`): `lps_eq` said the tail of recursor 0's list is not the block's list. -/
theorem zExit2TailNe {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_read_block k) (hnd : 64 ≤ nd)
    (han : (mkNAnonT T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    {a : IArgs T RbA} (hrs : RunSpec T.I a.a.nPd a.a.block)
    {R : SepProp} {ra : Int64} {t s u : MachineData} {g : G T} {cv : CValH}
    {sv lvls z1 : Handle} {eq2 : Option Bool} {sg0 sg1 sg2 : RState}
    {groups : List (List (CValH × Nat))} {recsL : List RecShape} {cw : List (BitVec 64)}
    {r0 : CValH × Nat × Nat × Bool × List RecRuleH} {post : MachineState → Prop}
    (hfx : TFx T nd a t s g)
    (hsp : u.regs.rsp = s.regs.rsp) (hbx : u.regs.rbx = s.regs.rbx)
    (h14 : u.regs.r14 = s.regs.r14) (h15 : u.regs.r15 = s.regs.r15)
    (hdf : u.df = false) (hkept : Kept s u)
    (hty0 : (cvTs a)[0]? = some cv) (hl : lps0 a = cv.levelParams)
    (hmsort : ∀ cv', (cvTs a)[0]? = some cv' →
      (@mSort RState T.I a.a.nPd (g.ns.headD 0) cv'.type) a.σ = .ok (sv, sg0))
    (hz1 : (@zeroLevelF2 RState T.I) sg0 = .ok (z1, sg1))
    (heq2 : (@lvlEq? RState T.I sv z1) sg1 = .ok (eq2, sg2))
    (hpl3 : (@paramLevelsMkF2 RState T.I (lps0 a)) sg2 = .ok (lvls, g.σ))
    (hgroups : (@blockGroups RState T.I (names a) lvls a.a.nPd a.a.nT
      ((ctors a).map fun c => (c.1, c.2.2))) g.σ = .ok (groups, g.σ))
    (hrecsL : (@mRecs RState T.I (names a) (recs a)) g.σ = .ok (recsL, g.σ))
    (hsort : (hi32 g.hdr 2).toNat = sv) (hlvlw : (hi32 g.hdr 3).toNat = lvls)
    (hr0 : (recs a)[0]? = some r0) (hne : r0.1.levelParams.drop 1 ≠ lps0 a)
    (hcsw : g.cs = (csA a ↦₆₄* cw) ∗
      memRegion (csA a + BitVec.ofNat 64 (8 * cw.length)) (24 * a.a.nC - 8 * cw.length))
    (hstands : ∀ e : Handle,
      Stands T a g.σ.store
        ⟨membersOf T a g.ns groups, recsL, a.a.nPd, e, sv, false, ipOf eq2, blockFlagsOf a.a.block⟩
        (hdrFin (g.hdr.set 2 (halves e sv)) (bitsOf false (ipOf eq2) (presUpTo a.a.block a.a.nT)))
        g.mw cw g.rw g.rt)
    (hmem : SepProp.Satisfies (TMem T nd a t ra R u.regs.rsp.toBitVec
      ((u.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (bitsOf false (ipOf eq2) false)) g) u.dmem)
    (hpost : ∀ st, Tgt T nd a R ra t st → post st) :
    Runs (Kraken.Labels.label! "ib_read_block__small") u post :=
  zExitSmallOf T nd hk hnd han hrs hfx hsp hbx h14 h15 hdf hkept hty0 hl hmsort hz1 heq2 hpl3 hgroups
    hrecsL hsort hlvlw (atRec0 T hr0 (Or.inr (Or.inl hne))) hcsw hstands hmem hpost

/-- **Exit 3** (`rb29`, `jne __small`): `lps_has` said the head of recursor 0's list is already in the block's
list, so the would-be eliminator name is not fresh. -/
theorem zExit3HeadMem {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_read_block k) (hnd : 64 ≤ nd)
    (han : (mkNAnonT T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    {a : IArgs T RbA} (hrs : RunSpec T.I a.a.nPd a.a.block)
    {R : SepProp} {ra : Int64} {t s u : MachineData} {g : G T} {cv : CValH}
    {sv lvls z1 : Handle} {eq2 : Option Bool} {sg0 sg1 sg2 : RState}
    {groups : List (List (CValH × Nat))} {recsL : List RecShape} {cw : List (BitVec 64)}
    {r0 : CValH × Nat × Nat × Bool × List RecRuleH} {post : MachineState → Prop}
    (hfx : TFx T nd a t s g)
    (hsp : u.regs.rsp = s.regs.rsp) (hbx : u.regs.rbx = s.regs.rbx)
    (h14 : u.regs.r14 = s.regs.r14) (h15 : u.regs.r15 = s.regs.r15)
    (hdf : u.df = false) (hkept : Kept s u)
    (hty0 : (cvTs a)[0]? = some cv) (hl : lps0 a = cv.levelParams)
    (hmsort : ∀ cv', (cvTs a)[0]? = some cv' →
      (@mSort RState T.I a.a.nPd (g.ns.headD 0) cv'.type) a.σ = .ok (sv, sg0))
    (hz1 : (@zeroLevelF2 RState T.I) sg0 = .ok (z1, sg1))
    (heq2 : (@lvlEq? RState T.I sv z1) sg1 = .ok (eq2, sg2))
    (hpl3 : (@paramLevelsMkF2 RState T.I (lps0 a)) sg2 = .ok (lvls, g.σ))
    (hgroups : (@blockGroups RState T.I (names a) lvls a.a.nPd a.a.nT
      ((ctors a).map fun c => (c.1, c.2.2))) g.σ = .ok (groups, g.σ))
    (hrecsL : (@mRecs RState T.I (names a) (recs a)) g.σ = .ok (recsL, g.σ))
    (hsort : (hi32 g.hdr 2).toNat = sv) (hlvlw : (hi32 g.hdr 3).toNat = lvls)
    (hr0 : (recs a)[0]? = some r0) (hne : r0.1.levelParams.length ≠ 0)
    (hmem0 : r0.1.levelParams.headD 0 ∈ lps0 a)
    (hcsw : g.cs = (csA a ↦₆₄* cw) ∗
      memRegion (csA a + BitVec.ofNat 64 (8 * cw.length)) (24 * a.a.nC - 8 * cw.length))
    (hstands : ∀ e : Handle,
      Stands T a g.σ.store
        ⟨membersOf T a g.ns groups, recsL, a.a.nPd, e, sv, false, ipOf eq2, blockFlagsOf a.a.block⟩
        (hdrFin (g.hdr.set 2 (halves e sv)) (bitsOf false (ipOf eq2) (presUpTo a.a.block a.a.nT)))
        g.mw cw g.rw g.rt)
    (hmem : SepProp.Satisfies (TMem T nd a t ra R u.regs.rsp.toBitVec
      ((u.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (bitsOf false (ipOf eq2) false)) g) u.dmem)
    (hpost : ∀ st, Tgt T nd a R ra t st → post st) :
    Runs (Kraken.Labels.label! "ib_read_block__small") u post :=
  zExitSmallOf T nd hk hnd han hrs hfx hsp hbx h14 h15 hdf hkept hty0 hl hmsort hz1 heq2 hpl3 hgroups
    hrecsL hsort hlvlw (atRec0 T hr0 (Or.inr (Or.inr ⟨hne, hmem0⟩))) hcsw hstands hmem hpost

theorem zExit4Flags {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_read_block k)
    {a : IArgs T RbA}
    {R : SepProp} {ra : Int64} {t s u : MachineData} {g : G T} {cv : CValH}
    {sv lvls z1 elim : Handle} {relps : List Handle} {eq2 : Option Bool} {sg0 sg1 sg2 : RState}
    {groups : List (List (CValH × Nat))} {recsL : List RecShape} {cw : List (BitVec 64)}
    {r0 : CValH × Nat × Nat × Bool × List RecRuleH} {post : MachineState → Prop}
    (hfx : TFx T nd a t s g)
    (hsp : u.regs.rsp = s.regs.rsp) (hbx : u.regs.rbx = s.regs.rbx)
    (h14 : u.regs.r14 = s.regs.r14) (h15 : u.regs.r15 = s.regs.r15)
    (hdf : u.df = false) (hkept : Kept s u)
    (hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block)
    (hty0 : (cvTs a)[0]? = some cv) (hl : lps0 a = cv.levelParams)
    (hmsort : ∀ cv', (cvTs a)[0]? = some cv' →
      (@mSort RState T.I a.a.nPd (g.ns.headD 0) cv'.type) a.σ = .ok (sv, sg0))
    (hz1 : (@zeroLevelF2 RState T.I) sg0 = .ok (z1, sg1))
    (heq2 : (@lvlEq? RState T.I sv z1) sg1 = .ok (eq2, sg2))
    (hpl3 : (@paramLevelsMkF2 RState T.I (lps0 a)) sg2 = .ok (lvls, g.σ))
    (hgroups : (@blockGroups RState T.I (names a) lvls a.a.nPd a.a.nT
      ((ctors a).map fun c => (c.1, c.2.2))) g.σ = .ok (groups, g.σ))
    (hrecsL : (@mRecs RState T.I (names a) (recs a)) g.σ = .ok (recsL, g.σ))
    (hsort : (hi32 g.hdr 2).toNat = sv)
    (hr0 : (recs a)[0]? = some r0) (hlps : r0.1.levelParams = elim :: relps)
    (hrel : relps = lps0 a) (hfresh : elim ∉ lps0 a) (hbdE : elim < 2 ^ 32)
    (hcnt : CountsOK T a g.ns) (htl : TlUpTo a a.a.nT) (hcp : CpUpTo a a.a.nC) (hcl : ClUpTo a a.a.nC)
    (hcsw : g.cs = (csA a ↦₆₄* cw) ∗
      memRegion (csA a + BitVec.ofNat 64 (8 * cw.length)) (24 * a.a.nC - 8 * cw.length))
    (hstands : Stands T a g.σ.store
      ⟨membersOf T a g.ns groups, recsL, a.a.nPd, elim, sv, true, ipOf eq2, blockFlagsOf a.a.block⟩
      (hdrFin (g.hdr.set 2 (halves elim sv)) (bitsOf true (ipOf eq2) (presUpTo a.a.block a.a.nT)))
      g.mw cw g.rw g.rt)
    (hmem : SepProp.Satisfies (TMem T nd a t ra R u.regs.rsp.toBitVec
      ((u.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (bitsOf true (ipOf eq2) false))
      { g with hdr := g.hdr.set 2 (halves elim sv) }) u.dmem)
    (hpost : ∀ st, Tgt T nd a R ra t st → post st) :
    Runs (Kraken.Labels.label! "ib_read_block__flags") u post :=
  have h2 : 2 < g.hdr.length := by rw [hfx.hdr.len]; omega
  have hsvlt : sv < 2 ^ 32 := by rw [← hsort]; exact (hi32 g.hdr 2).isLt
  (flags_runs T hk
    (zPflags T nd (zFxHdrW T nd (zFxScratch T nd hfx hsp hbx h14 h15 hdf hkept) (halves elim sv))
      rfl rfl
      (zReadBlockRun T (RbCut.split_some hblk) hty0 hr0 (RbCut.parts_len hblk).1
        (RbCut.parts_len hblk).2.1 hcnt htl hcp hcl
        (zMRun T (a := a) (g := { g with hdr := g.hdr.set 2 (halves elim sv) })
          (hmsort cv hty0) hz1 heq2 (hl ▸ hpl3) hgroups hrecsL)
        hlps hrel hfresh)
      (lo32_set2 g.hdr elim sv h2 hbdE) (hi32_set2 g.hdr elim sv h2 hsvlt) hstands hcsw)
    hmem).mono hpost

end ZExits

end ConLecheX86.F2.Prove.F11.Blk.RbTail
