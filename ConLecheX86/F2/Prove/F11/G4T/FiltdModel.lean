import ConLecheX86.Prove.F11.G4T.ClassesCtorsLemmas
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsCuts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FiltdModel

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.ClassesCtors.Filtd
open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.ClassesCtors ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## Two steps of the state monad (`AM RState = StateT RState (Except Exit)`) -/

/-! ## The bridge -/

variable (T : TierI)

/-- **`classCtorOf` IS `afterOpenM` after `openPisAtFvarsF`**: class `c = |G.cw|`'s constructor `Fl.ct`, read at
the state `G.g.σ`, is `afterOpenM` read at the state `openPisAtFvarsF` left. -/
theorem classCtorOf_filtd (a : IArgs T Cc) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf)
    {e0 : NestCtorNf} {esr : List NestCtorNf} {sl : Nat} {ihs : List (Nat × Nat)}
    {fvs : List Handle} {r : Handle} {σ' : RState}
    (hM  : a.a.ms[G.cw.length]? = some J.M)
    (hes : J.M.nfs.filter (·.ctor == Fl.ct.1.name) = e0 :: esr)
    (hsl : ∀ (st : RState), classMinorSlot (σ := RState) a.a.rd G.cw.length Fl.ct.1.name st
             = .ok ((sl, ihs), st))
    (hop : @openPisAtFvarsFF2 RState T.I Fl.ct.2 e0.ty (a.a.p.nP + a.a.p.k) G.g.σ
             = .ok (some (fvs, r), σ')) :
    @classCtorOfF2 RState T.I a.a.mode a.fe a.a.p a.a.formerTys a.a.rd a.a.ms G.cw.length Fl.ct G.g.σ
      = afterOpenM T a J.M Fl.ct (e0 :: esr) e0 ihs fvs σ' := by
  simp only [classCtorOfF2, afterOpenM, targetMajorAtF2, hM, pure_bind, hes]
  rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd.bind_eq_of (hsl G.g.σ), ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd.bind_eq_of hop]
  rfl

set_option linter.unusedVariables false in
theorem model_filtd (a : IArgs T Cc) (G : Gc T) (J : Gj) (Fl : Gf)
    {e0 : NestCtorNf} {esr : List NestCtorNf} {sl : Nat} {ihs : List (Nat × Nat)}
    {fvs : List Handle} {r : Handle} {σ' : RState}
    (hc  : G.cw.length < a.a.ms.length)
    (hM  : a.a.ms[G.cw.length]? = some J.M)
    (hj  : J.M.ctors[J.ys.length]? = some Fl.ct)
    (hes : J.M.nfs.filter (·.ctor == Fl.ct.1.name) = e0 :: esr)
    (hsl : ∀ (st : RState), classMinorSlot (σ := RState) a.a.rd G.cw.length Fl.ct.1.name st
             = .ok ((sl, ihs), st))
    (hop : @openPisAtFvarsFF2 RState T.I Fl.ct.2 e0.ty (a.a.p.nP + a.a.p.k) G.g.σ
             = .ok (some (fvs, r), σ'))
    (hmod : CtorM T a G J) :
    ccM T a 0 a.a.ms a.σ = (do
      let x ← afterOpenM T a J.M Fl.ct (e0 :: esr) e0 ihs fvs
      let xs ← coM T a G.cw.length (J.M.ctors.drop (J.ys.length + 1))
      let xss ← ccM T a (G.cw.length + 1) (a.a.ms.drop (G.cw.length + 1))
      pure (G.yss ++ (J.ys ++ x :: xs) :: xss)) σ' := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hj
  have hdrop : J.M.ctors.drop J.ys.length = Fl.ct :: J.M.ctors.drop (J.ys.length + 1) := by
    rw [List.drop_eq_getElem_cons hlt, hget]
  simp only [CtorM] at hmod
  rw [hmod, hdrop]
  simp only [coM, classCtorsOfF2, bind_assoc, pure_bind]
  exact bind_state_congr (classCtorOf_filtd T a G J Fl hM hes hsl hop)

section Reached
variable [XHost]

theorem RcOK.step (a : IArgs T Cc) {g : Rc T} {σ' : RState} {x' : KImg T.V} {φ' : Nat} {rt' : BitVec 64}
    (h : RcOK T a g)
    (hrep : KRep T.V a.fe x' σ') (hgeom : IGeom T g.x x') (hacc : KAcc T.V a.S a.B x')
    (hext : g.σ.store.Ext σ'.store) (hφ : φ' ≤ g.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ'.store g.x.img x'.img) (hrt : g.rt.toNat ≤ rt'.toNat)
    (hroom : IbRoomOK a.rb rt' a.rl) (henv : x'.env = g.x.env) :
    RcOK T a ⟨σ', x', φ', rt'⟩ :=
  ⟨hrep, ConLecheX86.F2.Prove.F11.IGeom.trans T h.2.1 hgeom, hacc, h.2.2.2.1.trans hext, Nat.le_trans hφ h.2.2.2.2.1,
    ConLecheX86.F2.Prove.F7.KPadsKept.trans h.2.2.2.1 hext h.2.2.2.2.2.1 hext_pk,
    Nat.le_trans h.2.2.2.2.2.2.1 hrt, hroom, henv.trans h.2.2.2.2.2.2.2.2⟩

omit [XHost] in
/-- **`FiltFacts` at a new reached state**: it touches the state only through the room's top `G.g.rt`, and only
as an upper bound, so a top that only grew is enough. -/
theorem FiltFacts.step (a : IArgs T Cc) (G : Gc T) (J : Gj) (Fl : Gf) {g' : Rc T}
    (h : FiltFacts T a G J Fl) (hrt : G.g.rt.toNat ≤ g'.rt.toNat) :
    FiltFacts T a { G with g := g' } J Fl :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, Nat.le_trans h.2.2.2.2.2 hrt⟩

end Reached

/-! ## The u32 bounds of a CS entry -/

section Cs
variable {cs : List (CValH × Nat)} {cw : List (BitVec 64)} {j : Nat} {ct : CValH × Nat}

end Cs

/-! ## The first entry's type, live at the reached state -/

/-! ## The JOIN's precondition, assembled -/

section Join
variable [XHost]

/-- **`JoinRegs` ASSEMBLED** from the pieces the machine proof has at the JOIN (its 16 conjuncts, in order).

Two hypotheses differ in form from `JoinRegs`'s own conjuncts, because that is what the callees give:

* the payload address comes as a `getD` (`MinorSlot.Answer`'s `rax = x.Ps.getD sl 0#64`), so `hP` is
  `a.a.Ps.getD O.sl 0#64 = O.P`; with `hslot` (which puts `O.sl` in range) and `hfits`
  (`|Ps| = |rd.slots|`) that gives `JoinRegs`'s `a.a.Ps[O.sl]? = some O.P`, proved here;
* `ib_open_pis`'s answer is taken as the three facts `resOpen (some (O.fvs, O.r)) g.σ s` unfolds to
  (`hrax`, `hlive`, `hfvs`), so `resOpen …` itself can be passed as `h.1`, `h.2.1`, `h.2.2`. -/
theorem JoinRegs.of (a : IArgs T Cc) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf) {g : Rc T} {O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go} {s : MachineData}
    (hct : CtorFacts T a { G with g := g } J s)
    (hfl : FiltFacts T a { G with g := g } J Fl)
    (hi : Fl.i = J.M.nfs.length)
    (hew : Fl.ew = ConLecheX86.Prove.F11.G4T.ClassesCtors.esAddrs Fl.as J.M.nfs Fl.ct.1.name)
    (hes : J.M.nfs.filter (·.ctor == Fl.ct.1.name) = O.e0 :: O.esr)
    (hslot : a.a.rd.slots[O.sl]? = some (ClassSlot.minor G.cw.length Fl.ct.1.name O.ihs))
    (hfits : MinorSlot.RdFits a.a.rd a.a.Ps)
    (hP : a.a.Ps.getD O.sl 0#64 = O.P)
    (hrax : s.regs.rax.toBitVec.toNat = O.r)
    (hlive : LiveE g.σ.store O.r)
    (hfvs : ∀ f ∈ O.fvs, ∃ i ty, g.σ.store.viewE? f = some (.fvar i ty) ∧ LiveE g.σ.store ty)
    (hn : O.fvs.length = Fl.ct.2)
    (hr0 : O.r ≠ 0)
    (hrdx : s.regs.rdx.toBitVec = O.F)
    (hlo : (Fl.E + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length)).toNat ≤ O.F.toNat)
    (hhi : O.F.toNat + 4 * O.fvs.length ≤ g.rt.toNat)
    (hmod : ccM T a 0 a.a.ms a.σ = (do
      let x ← afterOpenM T a J.M Fl.ct (O.e0 :: O.esr) O.e0 O.ihs O.fvs
      let xs ← coM T a G.cw.length (J.M.ctors.drop (J.ys.length + 1))
      let xss ← ccM T a (G.cw.length + 1) (a.a.ms.drop (G.cw.length + 1))
      pure (G.yss ++ (J.ys ++ x :: xs) :: xss)) g.σ) :
    JoinRegs T a G g J Fl O s := by
  refine ⟨hct, hfl, hi, hew, hes, hslot, ?_, hn, hlive, hfvs, hrax, hr0, hrdx, hlo, hhi, hmod⟩
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hslot
  have hlt' : O.sl < a.a.Ps.length := by rw [hfits.1]; exact hlt
  rw [← hP, List.getElem?_eq_getElem hlt', List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt']
  rfl

/-- **`CcBase` at a state that differs only in registers, flags and memory**, `rsp` unchanged: every clause of
`CcBase` is either about `t` alone (the three argument facts and the `∃ s0` clause) or one of the five given. -/
theorem CcBase.ofRegs (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (a : IArgs T Cc) {t s s' : MachineData}
    (h : CcBase T L nd a t s)
    (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hdf : s'.df = false) (hkept : Kept t s') : CcBase T L nd a t s' := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, h8, h9⟩ := h
  exact ⟨by rw [hrsp]; exact h1, by rw [h14]; exact h2, by rw [h15]; exact h3, hdf, hkept, h6, h7, h8, h9⟩

/-- **The whole JOIN precondition** in one line. -/
theorem JoinPre.of (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (a : IArgs T Cc) (t : MachineData) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj)
    (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf) {g : Rc T} {O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go} {s : MachineData} (hb : CcBase T L nd a t s)
    (hr : JoinRegs T a G g J Fl O s) :
    JoinPre T L nd a t G g J Fl O s :=
  ⟨hb, hr⟩

end Join

/-! ## The region's call of `ib_open_pis` -/

section OpenPis

set_option linter.unusedVariables false in
def opArgs (a : IArgs T Cc) (G : Gc T) (J : Gj) (Fl : Gf) (e0 : NestCtorNf) : IArgs T OpA where
  S := a.S
  B := a.B
  fe := a.fe
  x := G.g.x
  σ := G.g.σ
  φ := G.g.φ
  lo := a.lo
  lim := a.lim
  rb := a.rb
  rt := G.g.rt
  rl := a.rl
  a := { n := Fl.ct.2, e := e0.ty, i := a.a.p.nP + a.a.p.k }

set_option linter.unusedVariables false in
theorem opArgs_out (a : IArgs T Cc) (G : Gc T) (J : Gj) (Fl : Gf) (e0 : NestCtorNf)
    {fvs : List Handle} {r : Handle} {σ' : RState} {rt' F : BitVec 64} {s : MachineData}
    (hres : resOpen (some (fvs, r)) σ' s)
    (hlen : fvs.length = Fl.ct.2)
    (hrdx : s.regs.rdx.toBitVec = F)
    (hrt : G.g.rt = Fl.E + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length))
    (hlo : G.g.rt.toNat ≤ F.toNat)
    (hhi : F.toNat + 4 * fvs.length ≤ rt'.toNat) :
    fvs.length = Fl.ct.2 ∧ LiveE σ'.store r ∧
      (∀ f ∈ fvs, ∃ i ty, σ'.store.viewE? f = some (.fvar i ty) ∧ LiveE σ'.store ty) ∧
      s.regs.rax.toBitVec.toNat = r ∧ s.regs.rdx.toBitVec = F ∧
      (Fl.E + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length)).toNat ≤ F.toNat ∧
      F.toNat + 4 * fvs.length ≤ rt'.toNat :=
  ⟨hlen, hres.2.1, hres.2.2, hres.1, hrdx, by rw [← hrt]; exact hlo, hhi⟩

theorem opArgs_args (a : IArgs T Cc) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf) (e0 : NestCtorNf) {t : MachineData}
    (hdi : t.regs.rdi.toBitVec = BitVec.ofNat 64 Fl.ct.2) (hnf : Fl.ct.2 < 2 ^ 32)
    (hsi : t.regs.rsi.toBitVec = BitVec.ofNat 64 e0.ty) (hty : e0.ty < 2 ^ 32)
    (hdx : t.regs.rdx.toBitVec.toNat = a.a.p.nP + a.a.p.k)
    (hlive : LiveE G.g.σ.store e0.ty) :
    t.regs.rdi.toBitVec.toNat = (opArgs T a G J Fl e0).a.n ∧
      t.regs.rsi.toBitVec.toNat = (opArgs T a G J Fl e0).a.e ∧
      t.regs.rdx.toBitVec.toNat = (opArgs T a G J Fl e0).a.i ∧
      LiveE (opArgs T a G J Fl e0).σ.store (opArgs T a G J Fl e0).a.e := by
  refine ⟨?_, ?_, hdx, hlive⟩
  · rw [hdi]
    show (BitVec.ofNat 64 Fl.ct.2).toNat = Fl.ct.2
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  · rw [hsi]
    show (BitVec.ofNat 64 e0.ty).toNat = e0.ty
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hty (by omega))

end OpenPis

/-! ## The whole JOIN precondition, from the cut and the two calls' posts, in one step -/

section Compose
variable [XHost]

set_option linter.unusedVariables false in
theorem joinPre_of_call (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (a : IArgs T Cc) (t : MachineData) (G : Gc T)
    (J : Gj) (Fl : Gf) {σ' : RState} {x' : KImg T.V} {φ' : Nat} {rt' : BitVec 64} {O : Go}
    {s s' : MachineData}
    (hb : CcBase T L nd a t s) (hct : CtorFacts T a G J s) (hmod : CtorM T a G J)
    (hfl : FiltFacts T a G J Fl) (hi : Fl.i = J.M.nfs.length)
    (hew : Fl.ew = esAddrs Fl.as J.M.nfs Fl.ct.1.name)
    (hrt : G.g.rt = Fl.E + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length))
    (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hdf : s'.df = false) (hkept : Kept t s')
    (hbx : s'.regs.rbx = s.regs.rbx) (h12 : s'.regs.r12 = s.regs.r12) (hbp : s'.regs.rbp = s.regs.rbp)
    (h13 : s'.regs.r13 = s.regs.r13)
    (hrep : KRep T.V a.fe x' σ') (hgeom : IGeom T G.g.x x') (hacc : KAcc T.V a.S a.B x')
    (hext : G.g.σ.store.Ext σ'.store) (hφ : φ' ≤ G.g.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept G.g.σ.store σ'.store G.g.x.img x'.img) (hrtle : G.g.rt.toNat ≤ rt'.toNat)
    (hroom : IbRoomOK a.rb rt' a.rl) (henv : x'.env = G.g.x.env)
    (hout : O.fvs.length = Fl.ct.2 ∧ LiveE σ'.store O.r ∧
      (∀ f ∈ O.fvs, ∃ i ty, σ'.store.viewE? f = some (.fvar i ty) ∧ LiveE σ'.store ty) ∧
      s'.regs.rax.toBitVec.toNat = O.r ∧ s'.regs.rdx.toBitVec = O.F ∧
      (Fl.E + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length)).toNat ≤ O.F.toNat ∧
      O.F.toNat + 4 * O.fvs.length ≤ rt'.toNat)
    (hslot : a.a.rd.slots[O.sl]? = some (ClassSlot.minor G.cw.length Fl.ct.1.name O.ihs))
    (hP : a.a.Ps.getD O.sl 0#64 = O.P) (hfits : MinorSlot.RdFits a.a.rd a.a.Ps)
    (hes : J.M.nfs.filter (·.ctor == Fl.ct.1.name) = O.e0 :: O.esr) (hr0 : O.r ≠ 0)
    (hsl : ∀ (st : RState), classMinorSlot (σ := RState) a.a.rd G.cw.length Fl.ct.1.name st
             = .ok ((O.sl, O.ihs), st))
    (hop : @openPisAtFvarsFF2 RState T.I Fl.ct.2 O.e0.ty (a.a.p.nP + a.a.p.k) G.g.σ
             = .ok (some (O.fvs, O.r), σ')) :
    JoinPre T L nd a t G ⟨σ', x', φ', rt'⟩ J Fl O s' := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hct
  have hrc : RcOK T a (⟨σ', x', φ', rt'⟩ : Rc T) :=
    RcOK.step T a c6 hrep hgeom hacc hext hφ hext_pk hrtle hroom henv
  exact JoinPre.of T L nd a t G J Fl (CcBase.ofRegs T L nd a hb hrsp h14 h15 hdf hkept)
    (JoinRegs.of T a G J Fl
      ⟨c1, c2, c3, c4, c5, hrc, c7, by rw [hbx]; exact c8, by rw [h12]; exact c9,
        by rw [hbp]; exact c10, by rw [h13]; exact c11, TyDsLive.ext hext c12⟩
      (FiltFacts.step T a G J Fl hfl hrtle) hi hew hes hslot hfits hP
      hout.2.2.2.1 hout.2.1 hout.2.2.1 hout.1 hr0 hout.2.2.2.2.1 hout.2.2.2.2.2.1 hout.2.2.2.2.2.2
      (model_filtd T a G J Fl c1 c2 hfl.2.1 hes hsl hop hmod))

set_option linter.unusedVariables false in
/-- **THE CHECK**: `wpS_callIE`'s `hret` for the `ib_open_pis` call, at the ghost `y := opArgs T a G J Fl O.e0`
and the answer `v := some (O.fvs, O.r)`, together with the cut's facts and the memory's pure parts, gives the
JOIN's precondition at the state the call rule hands back, `afterCall s s0`, by ONE application.

Every hypothesis is `hret`'s argument in its own form, with
`openPisIC`'s own `sig` put in: `sig.res` is `resOpen`, `sig.view` is the default `fun _ fe _ => fe` (so
`KRep T.V (sig.view y.a y.fe v) x' σ'` is `KRep T.V y.fe x' σ'`), `m y.a y.fe y.σ` is `openPisAtFvarsF` at
`y`'s three arguments and `y`'s state, and `xpost y v _ x'` is `henv`. `hlen`, `hlo`, `hhi` are the pure parts
of `sig.out` at `some (fvs, _)` (`⌜fvs.length = x.n⌝` and `RoomWith`'s two bounds); `hF` names `rdx` at the
return. The nine register facts of the JOIN state are `rfl` and `CcBase`'s own `Kept t s`. -/
example (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (a : IArgs T Cc) (t : MachineData) (G : Gc T) (J : Gj) (Fl : Gf)
    (O : Go) (s s0 : MachineData) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (hm : @openPisAtFvarsFF2 RState T.I (opArgs T a G J Fl O.e0).a.n (opArgs T a G J Fl O.e0).a.e
            (opArgs T a G J Fl O.e0).a.i (opArgs T a G J Fl O.e0).σ = .ok (some (O.fvs, O.r), σ'))
    (hres : resOpen (some (O.fvs, O.r)) σ' (afterCall s s0).noMem)
    (hrep : KRep T.V (opArgs T a G J Fl O.e0).fe x' σ')
    (hgeom : IGeom T (opArgs T a G J Fl O.e0).x x')
    (hacc : KAcc T.V (opArgs T a G J Fl O.e0).S (opArgs T a G J Fl O.e0).B x')
    (hext : (opArgs T a G J Fl O.e0).σ.store.Ext σ'.store)
    (hφ : φ' ≤ (opArgs T a G J Fl O.e0).φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept (opArgs T a G J Fl O.e0).σ.store σ'.store (opArgs T a G J Fl O.e0).x.img x'.img)
    (hrtle : (opArgs T a G J Fl O.e0).rt.toNat ≤ rt'.toNat)
    (hroom : IbRoomOK (opArgs T a G J Fl O.e0).rb rt' (opArgs T a G J Fl O.e0).rl)
    (henv : x'.env = (opArgs T a G J Fl O.e0).x.env)
    (hlen : O.fvs.length = (opArgs T a G J Fl O.e0).a.n)
    (hF : (afterCall s s0).regs.rdx.toBitVec = O.F)
    (hlo : (opArgs T a G J Fl O.e0).rt.toNat ≤ O.F.toNat)
    (hhi : O.F.toNat + 4 * O.fvs.length ≤ rt'.toNat)
    (hb : CcBase T L nd a t s) (hct : CtorFacts T a G J s) (hmod : CtorM T a G J)
    (hfl : FiltFacts T a G J Fl) (hi : Fl.i = J.M.nfs.length)
    (hew : Fl.ew = esAddrs Fl.as J.M.nfs Fl.ct.1.name)
    (hrt : G.g.rt = Fl.E + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length))
    (hslot : a.a.rd.slots[O.sl]? = some (ClassSlot.minor G.cw.length Fl.ct.1.name O.ihs))
    (hP : a.a.Ps.getD O.sl 0#64 = O.P) (hfits : MinorSlot.RdFits a.a.rd a.a.Ps)
    (hes : J.M.nfs.filter (·.ctor == Fl.ct.1.name) = O.e0 :: O.esr) (hr0 : O.r ≠ 0)
    (hsl : ∀ (st : RState), classMinorSlot (σ := RState) a.a.rd G.cw.length Fl.ct.1.name st
             = .ok ((O.sl, O.ihs), st)) :
    JoinPre T L nd a t G ⟨σ', x', φ', rt'⟩ J Fl O (afterCall s s0) :=
  joinPre_of_call T L nd a t G J Fl hb hct hmod hfl hi hew hrt rfl rfl rfl rfl hb.2.2.2.2.1
    rfl rfl rfl rfl hrep hgeom hacc hext hφ hext_pk hrtle hroom henv
    (opArgs_out T a G J Fl O.e0 hres hlen hF hrt hlo hhi) hslot hP hfits hes hr0 hsl hm

end Compose

end ConLecheX86.F2.Prove.F11.G4T.ClassesCtors.Filtd
