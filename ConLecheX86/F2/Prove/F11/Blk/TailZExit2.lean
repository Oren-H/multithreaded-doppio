import ConLecheX86.F2.Prove.F11.Blk.ReadBlockTailDefs2
import ConLecheX86.F2.Gen.OpenIf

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

section ZExit

variable [XHost] (T : TierI) (nd : Nat)

theorem hdrN_set_free {a : IArgs T RbA} {hdr : List (BitVec 64)} {nc j : Nat} (v : BitVec 64)
    (h : HdrN a hdr nc) (h0 : j ≠ 0) (h1 : j ≠ 1) (h4 : j ≠ 4) (h5 : j ≠ 5) (h6 : j ≠ 6)
    (h7 : j ≠ 7) (h8 : j ≠ 8) : HdrN a (hdr.set j v) nc :=
  have e : ∀ i, i ≠ j → (hdr.set j v).getD i 0#64 = hdr.getD i 0#64 :=
    fun _ hi => X86WP.Heap.getD_set_ne hdr _ _ hi.symm
  ⟨by rw [List.length_set]; exact h.len,
    by simp only [lo32, e 0 (Ne.symm h0)]; exact h.k,
    by simp only [hi32, e 0 (Ne.symm h0)]; exact h.nc,
    by simp only [lo32, e 1 (Ne.symm h1)]; exact h.nr,
    by simp only [hi32, e 1 (Ne.symm h1)]; exact h.np,
    by rw [e 5 (Ne.symm h5)]; exact h.blk,
    by rw [e 6 (Ne.symm h6)]; exact h.ms,
    by rw [e 7 (Ne.symm h7)]; exact h.cs,
    by rw [e 8 (Ne.symm h8)]; exact h.rs,
    by rw [e 4 (Ne.symm h4)]; exact h.lps⟩

theorem zFxScratch {a : IArgs T RbA} {t s s' : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    (hsp : s'.regs.rsp = s.regs.rsp) (hbx : s'.regs.rbx = s.regs.rbx)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hdf : s'.df = false) (hkept : Kept s s') : TFx T nd a t s' g :=
  { hfx with
    sp := by rw [hsp]; exact hfx.sp
    r14 := by rw [h14]; exact hfx.r14
    r15 := by rw [h15]; exact hfx.r15
    df := hdf
    kept := ⟨hkept.1.trans hfx.kept.1, hkept.2.1.trans hfx.kept.2.1,
      hkept.2.2.1.trans hfx.kept.2.2.1, hkept.2.2.2.trans hfx.kept.2.2.2⟩
    rbx := by rw [hbx]; exact hfx.rbx }

/-- **`TFx` survives the write into SHAPE word 2**: the ghost's header changes, and the only
field of `TFx` that reads it is `hdr : HdrN a g.hdr g.nc`, which `hdrN_set_free` carries. The value is free, so
this holds for `halves e sv` with no bound on `e` or `sv`; `hi32_setW` / `hdrN_setW` remain the lemmas for the `putW` form of a narrow store. -/
theorem zFxHdrW {a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g) (v : BitVec 64) :
    TFx T nd a t s { g with hdr := g.hdr.set 2 v } :=
  { hfx with
    hdr := hdrN_set_free T (j := 2) v hfx.hdr (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) }

theorem zMRun {a : IArgs T RbA} {g : G T} {cv : CValH} {sv lvls z : Handle} {eq : Option Bool}
    {groups : List (List (CValH × Nat))} {recsL : List RecShape} {s1 s2 s3 : RState}
    (hsort : (@mSort RState T.I a.a.nPd (g.ns.headD 0) cv.type) a.σ = .ok (sv, s1))
    (hzero : (@zeroLevelF2 RState T.I) s1 = .ok (z, s2))
    (heq : (@lvlEq? RState T.I sv z) s2 = .ok (eq, s3))
    (hlps : (@paramLevelsMkF2 RState T.I cv.levelParams) s3 = .ok (lvls, g.σ))
    (hgroups : (@blockGroups RState T.I (names a) lvls a.a.nPd a.a.nT
      ((ctors a).map fun c => (c.1, c.2.2))) g.σ = .ok (groups, g.σ))
    (hrecs : (@mRecs RState T.I (names a) (recs a)) g.σ = .ok (recsL, g.σ)) :
    MRun T a g cv sv lvls eq groups recsL :=
  { mid := ⟨s1, s2, s3, z, hsort, hzero, heq, hlps⟩
    groups := hgroups
    recsL := hrecs }

theorem zPsmall {a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    {cv : CValH} {sv lvls : Handle} {eq : Option Bool} {groups : List (List (CValH × Nat))}
    {recsL : List RecShape} {cw : List (BitVec 64)}
    (hty0 : (cvTs a)[0]? = some cv)
    (hsort : (hi32 g.hdr 2).toNat = sv) (hlvlw : (hi32 g.hdr 3).toNat = lvls)
    (hmid : MRun T a g cv sv lvls eq groups recsL)
    (hsmall : ∀ r, (recs a)[0]? = some r →
      (match r.1.levelParams with
        | [] => none
        | elim :: relps => if relps == cv.levelParams && !cv.levelParams.contains elim then some elim
          else none) = (none : Option Handle))
    (hcsw : g.cs = (csA a ↦₆₄* cw) ∗
      memRegion (csA a + BitVec.ofNat 64 (8 * cw.length)) (24 * a.a.nC - 8 * cw.length))
    (hstands : ∀ e : Handle,
      Stands T a g.σ.store
        ⟨membersOf T a g.ns groups, recsL, a.a.nPd, e, sv, false, ipOf eq, blockFlagsOf a.a.block⟩
        (hdrFin (g.hdr.set 2 (halves e sv)) (bitsOf false (ipOf eq) (presUpTo a.a.block a.a.nT)))
        g.mw cw g.rw g.rt) :
    Psmall T nd a t s g cv sv lvls eq groups recsL cw :=
  { hfx with
    ty0 := hty0
    sort := hsort
    lvlw := hlvlw
    run := hmid
    small := hsmall
    csw := hcsw
    stands := hstands }

theorem zPflags {a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    {p : BlockShape} {bits : Nat} {rt' : BitVec 64} {cw : List (BitVec 64)}
    (hbits : bits = bitsOf p.large p.isProp false)
    (hrtq : rt' = g.rt)
    (hrun : (@readBlockF2 RState T.I a.a.nPd a.a.block) a.σ = .ok (.ok p, g.σ))
    (helim : (lo32 g.hdr 2).toNat = p.elim)
    (hsortw : (hi32 g.hdr 2).toNat = p.resSort)
    (hstands : Stands T a g.σ.store p
      (hdrFin g.hdr (bitsOf p.large p.isProp (presUpTo a.a.block a.a.nT))) g.mw cw g.rw rt')
    (hcsw : g.cs = (csA a ↦₆₄* cw) ∗
      memRegion (csA a + BitVec.ofNat 64 (8 * cw.length)) (24 * a.a.nC - 8 * cw.length)) :
    Pflags T nd a t s g p bits rt' cw :=
  { hfx with
    bits := hbits
    rtq := hrtq
    run := hrun
    elim := helim
    sortw := hsortw
    stands := hstands
    csw := hcsw }

/-- **The ghost's model state, image and fuel move with a call**.

`TFx` carries the cut's own four facts at the ghost (`repG`, `geoG`, `kaccG`, `φleG`, and `ext` for the store)
and reads `g.σ`, `g.x`, `g.φ` nowhere else -- `Fx`'s own `rep`/`geo`/`kacc`/`φle` are at the ENTRY's image, which
no call moves. So a call that hands back a new state, image and fuel changes
exactly those five fields, and `hdr`, `ms`, `nidx`, `nm`, `rs`, `cnt`, `tl`, `cp`, `cl`, `rooms`, `racc`,
`rtle`, `split`, `tlen`, `rlen`, `rbx` and the whole `Fx` part are `hfx` verbatim. -/
theorem zFxModel {a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    {x' : KImg T.V} {σ' : RState} {φ' : Nat}
    (hrep : KRep T.V a.fe x' σ') (hgeo : ConLecheX86.F2.Prove.F11.IGeom T a.x x')
    (hkacc : KAcc T.V a.S a.B x') (hφ : φ' ≤ a.φ) (hext : a.σ.store.Ext σ'.store)
    (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img) :
    TFx T nd a t s { g with σ := σ', x := x', φ := φ' } :=
  { hfx with repG := hrep, geoG := hgeo, kaccG := hkacc, φleG := hφ, ext := hext, ext_pk := hext_pk }

theorem cg_top_add {base top lim : BitVec 64} {n : Nat} (h : IbRoomOK base top lim)
    (hn : 4 * n ≤ lim.toNat - top.toNat) :
    (top + BitVec.ofNat 64 (round8 (4 * n))).toNat = top.toNat + round8 (4 * n) := by
  have h2 := h.le2
  have h3 := h.al_top
  have h4 := h.al_lim
  have hl := lim.isLt
  have hr : round8 (4 * n) ≤ lim.toNat - top.toNat := by simp only [round8]; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := round8 (4 * n)) (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

end ZExit

end ConLecheX86.F2.Prove.F11.Blk.RbTail
