import ConLecheX86.F2.Prove.F7.Infer.AppMem
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.DomMatchLv.Contract
import ConLecheX86.F2.Prove.Head.KForm
import ConLecheX86.F2.Prove.F5c.CtFacts
import ConLecheX86.Hand.Lx.CtAtX
import ConLecheX86.Compose.Bridge.RefinePost

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F5c (LPLists u32Of)
open ConLecheX86.Prove.Env (EnvImg EnvCells CRecOK)
open ConLecheX86.F2.Prove.F7.DomMatchLv (domMatchLv dmLvC LvA ListsOK)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-! ## The cells with the environment's words apart -/

/-- The environment's cells without its first area and that area's base word. -/
def EnvTail (S : BitVec 64) (e : EnvImg) : SepProp :=
  (e.rb ↦₆₄* e.rws) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗ ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗ ((S + 1392#64) ↦₆₄ e.rb) ∗
    ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws)

/-- The reduction state's cells without the arena, the environment's words and their base word. -/
def KRestE [XHost] (W : KView) (S B : BitVec 64) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗ HotCellsLam2 S x.img.tlam ∗ HotCellsPi2 S x.img.tpi ∗
    (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells S x.tv ∗ EnvTail S x.env ∗ (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs) ∗
    (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptCells S B x.kept

theorem KCells_env [XHost] (W : KView) (S B : BitVec 64) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x =
      (X86WP.Heap.pointsToWords32 B x.img.us) ∗ ((x.env.eb ↦₆₄* x.env.ews) ∗ (((S + 1248#64) ↦₆₄ x.env.eb) ∗ KRestE W S B x)) := by
  have he : (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells S B x.env = EnvCells S x.env := rfl
  delta F2.Prove.F7.KCells StoreCells2 KRestE EnvTail
  have h2 := ConLecheX86.Hand.Lx.CtAtX.ct_envCells_two S x.env
  rw [he, h2]
  ac_rfl

/-! ## The knot form -/

structure LvK where
  hd : Handle
  e : Handle
  t : Handle
  top : BitVec 64
  cs : List (BitVec 32)
  kb : BitVec 64
  us : Handle

def LvK.args (x : LvK) : Array Handle := (x.cs.map BitVec.toNat).toArray

def LvK.regs (σ : RState) (x : LvK) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec.toNat = x.t ∧ t.regs.rdx.toBitVec.toNat = 0 ∧ t.regs.r10.toBitVec = x.top ∧
    t.regs.r11.toBitVec.toNat = x.cs.length ∧ 4 * x.cs.length ≤ x.top.toNat ∧ (σ.store.decodeE x.e).isSome ∧ (σ.store.decodeE x.t).isSome ∧
    (∀ v ∈ x.cs, (σ.store.decodeE v.toNat).isSome) ∧ t.regs.rbx.toBitVec = x.kb ∧ t.regs.r12.toBitVec = t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.us + 4)) ∧
    (∀ v ∈ x.cs, lbrCut σ.store v.toNat 0 = true) ∧ ∀ E, σ.store.decodeE x.e = some E → E.looseBVarsBounded x.cs.length = true

def LvK.xcells (x : LvK) : SepProp := ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs

def lpsOff (e : EnvImg) (o : Nat) : Nat := Store.fld (e.ews.getD (o + 1) 0) 32 32

/-- What is known of the constant, its record in the environment's words, and where its names stand. -/
def LvK.found (fe : EnvV) (σ : RState) (e : EnvImg) (x : LvK) : Prop :=
  ∃ nm usL c o, σ.store.viewE? x.hd = some (.const nm x.us) ∧ σ.store.viewLs? x.us = some usL ∧ fe.base.findH σ.store nm = some c ∧ usL.length = c.cv.lps.length ∧
    1 ≤ usL.length ∧ CRecOK e.ews e.et o c ∧ x.kb = e.eb + BitVec.ofNat 64 (4 * (2 * lpsOff e o + 1))

/-- **The model**: the match with the constant's names and levels, a read. -/
def lvH (fe : EnvV) (x : LvK) : RM Bool := fun σ =>
  match σ.store.viewE? x.hd with
  | some (.const nm us) =>
    match σ.store.viewLs? us, fe.base.findH σ.store nm with
    | some usL, some c => .ok (domMatchLv σ.store c.cv.lps usL x.args x.args.size x.args.size x.e 0 x.t, σ)
    | _, _ => .ok (false, σ)
  | _ => .ok (false, σ)

theorem lvH_ok {fe : EnvV} {x : LvK} {σ : RState} {nm : Handle} {usL : List Handle} {c : CInfoH} (h1 : σ.store.viewE? x.hd = some (.const nm x.us))
    (h2 : σ.store.viewLs? x.us = some usL) (h3 : fe.base.findH σ.store nm = some c) :
    lvH fe x σ = .ok (domMatchLv σ.store c.cv.lps usL x.args x.args.size x.args.size x.e 0 x.t, σ) := by
  simp only [lvH, h1, h2, h3]

section

variable [XHost] (W : KView)

def lvSig : ConLecheX86.Prove.F7.KSig LvK Bool :=
  { regs := LvK.regs, res := fun b _ s => s.regs.rax.toBitVec.toNat = b.toNat, xcells := LvK.xcells,
    xacc := fun x => RdOK (x.top - BitVec.ofNat 64 (4 * x.cs.length)) (4 * x.cs.length) }

/-- **`dom_match_lv` in the knot form.** -/
def dmLvK : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) LvK) :=
  ConLecheX86.F2.Prove.Head.rmCQ (ConLecheX86.F2.Prove.F7.KView.withEnv W) lvSig (fun fe σ xi x => x.found fe σ xi.env) (fun _ _ _ _ _ _ _ _ => True) (fun x fe _ => lvH fe x) fuelTop

/-- What the caller owns and lends: the word list and the lists' own cells. -/
def lvOwn (x : LvA) (_ : MachineData) : SepProp := (x.L.xb ↦₆₄* x.L.xws) ∗ (x.L.ks.own ∗ x.L.vs.own)

/-- `dom_match_lv`'s contract with the names' and levels' words lent. -/
theorem dmLvC_lent {e : Int64} (h : dmLvC.Meets 0 e) : (lendC dmLvC lvOwn (fun x t => GoCells x.toGoA t) (fun x t _ => GoCells x.toGoA t)).Meets 0 e := by
  refine meets_lend h lvOwn (fun x _ => x.L.cells) (fun x t => GoCells x.toGoA t) (fun x t _ => GoCells x.toGoA t)
    (fun x t => ConLecheX86.Prove.F5c.LPLend.lends_lists x.L) (fun x t => ?_) (fun x t s => ?_) (fun x t s => ?_)
  · show x.L.cells ∗ GoCells x.toGoA t ⊢ GoCells x.toGoA t ∗ x.L.cells
    exact Entails.of_eq (sepConj_comm _ _)
  · show GoCells x.toGoA t ∗ x.L.cells ⊢ GoCells x.toGoA t ∗ anyHeap
    exact sepConj_mono_right (entails_anyHeap _)
  · simp only [GoCells]
    repeat (first
      | exact SepProp.NoRO.pointsTo64 _ _ | exact ConLecheX86.F2.Prove.F5c.CtAt.Facts.words32_noRO _ _
      | exact ConLecheX86.F2.Prove.F5c.CtAt.Facts.words32s_noRO _ _ | exact SepProp.NoRO.memRegion _ _
      | refine SepProp.NoRO.sepConj ?_ ?_)

/-- The rest of the reduction state's cells at the call. -/
def lvRest (a : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) LvK) : SepProp :=
  ((a.S + 1248#64) ↦₆₄ a.x.env.eb) ∗ KRestE W a.S a.B a.x ∗ ConLecheX86.Prove.F7.FuelCell a.S a.φ ∗ ConLecheX86.Prove.F7.TowerCell a.S a.e

set_option maxHeartbeats 1000000 in
/-- **From `dmLvC` to the knot form.** -/
theorem dmLvK_of (h : dmLvC.Meets 0 (Kraken.Labels.label! "dom_match_lv")) : (dmLvK W).Meets 0 (Kraken.Labels.label! "dom_match_lv") := by
  refine ConLecheX86.Compose.Bridge.Contract.Meets.refine_post (dmLvC_lent h) ?_
  intro a t m R hargs hacc _
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, h10, h11, htop, hde, hdt, hcs, hbx, h12, hcl, hbd⟩, hrep, hn1, hn2, hslack, hneed⟩, nm, usL, c, o, hv, hvl, hfd, hle, h1, hrec, hkb⟩ := hargs
  obtain ⟨hka, hxacc, harea⟩ := hacc
  have hok := hrep.1
  have henv : ConLecheX86.F2.Prove.Env.EnvRep a.σ.store a.fe a.x.img a.x.env := hrep.2.2.1.1
  have hEacc : ConLecheX86.Prove.Env.EnvAcc a.x.env := hka.2.2.1
  obtain ⟨-, -, -, -, -, hus32, hdl, -⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hok hv
  obtain ⟨usL', hvl', hcnt, hul32, husb, hustop, hush, hulv⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.ls_facts hok hdl
  have e : usL = usL' := Option.some.inj (hvl.symm.trans hvl')
  subst e
  obtain ⟨hcnt0, hlpsb, hoffl, hlpsh, ho6⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.crec_lps hrec henv.et_le
  have htl : a.x.img.top ≤ a.x.img.us.length := by rw [hok.arena.len, hok.top]; exact hok.wf.top_le
  have hsz : a.a.args.size = a.a.cs.length := by simp [LvK.args]
  have hsplit : (dmLvK W).pre a t.noMem = ((lvOwn (⟨⟨a.σ.store, a.x.img, a.lim, a.lo, a.a.top, a.a.cs⟩, ⟨a.x.env.eb, a.x.env.ews, .ext (2 * lpsOff a.x.env o + 1), .arena (a.a.us + 4),
      c.cv.lps, usL⟩⟩ : LvA) t.noMem ∗ GoCells ⟨a.σ.store, a.x.img, a.lim, a.lo, a.a.top, a.a.cs⟩ t.noMem) ∗ lvRest W a) := by
    show (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) a.S a.B a.x ∗ ConLecheX86.Prove.F7.KnotWords a.S a.lim a.φ a.e ∗ a.a.xcells ∗
      memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)) = _
    rw [KCells_env]
    simp only [lvOwn, GoCells, lvRest, ConLecheX86.F2.Prove.F5c.CtAt.Facts.own_ext, ConLecheX86.F2.Prove.F5c.CtAt.Facts.own_arena, sepConj_emp, LvK.xcells,
      ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell]
    rw [h14, h15]
    ac_rfl
  refine ⟨_, _, Entails.of_eq hsplit, ?_, ?_, ?_, fun _ _ h => h⟩
  ·
    refine ⟨⟨hok, ?_, h10, h11, htop, ?_, ?_, ?_, hcs⟩, ⟨usL.length, h1, hle.symm, rfl, ⟨?_, ⟨?_, fun i hi => ?_⟩, ⟨?_, fun i hi => ?_⟩, fun v hv => hulv v (List.mem_of_mem_take hv), henv.eb_geom.2⟩,
      ⟨2 * lpsOff a.x.env o, rfl, ?_⟩, ⟨_, rfl⟩, ?_, h12⟩, hcl, fun E hE => ?_⟩
    · unfold ConLecheX86.Prove.F7.cStackSlack at hslack; show a.lo.toNat + 64 ≤ a.lim.toNat; omega
    · show (a.σ.store.decodeE t.noMem.regs.rdi.toBitVec.toNat).isSome; rw [hdi]; exact hde
    · show (a.σ.store.decodeE t.noMem.regs.rsi.toBitVec.toNat).isSome; rw [hsi]; exact hdt
    · show t.noMem.regs.rdx.toBitVec.toNat < satLbr; rw [hdx]; decide
    · show usL.length = min c.cv.lps.length usL.length; omega
    · show 2 * lpsOff a.x.env o + 1 + usL.length ≤ 2 * a.x.env.ews.length; rw [hle]; exact hlpsb
    · show u32Of a.x.env.ews (2 * lpsOff a.x.env o + 1 + i) = _
      exact hlpsh i (by omega)
    · show a.a.us + 4 + usL.length ≤ _; omega
    · exact hush i hi
    · show u32Of a.x.env.ews (2 * lpsOff a.x.env o) = usL.length
      have e := ConLecheX86.Hand.Lx.CtAtX.u32Of_count a.x.env.ews (lpsOff a.x.env o)
      rw [Nat.add_sub_cancel] at e
      rw [e, hle]; exact hcnt0
    · show t.noMem.regs.rbx.toBitVec = a.x.env.eb + BitVec.ofNat 64 (4 * (2 * lpsOff a.x.env o + 1))
      rw [hbx]; exact hkb
    · show E.looseBVarsBounded (t.noMem.regs.rdx.toBitVec.toNat + a.a.cs.length) = true
      have hE' : a.σ.store.decodeE t.noMem.regs.rdi.toBitVec.toNat = some E := hE
      rw [hdi] at hE'
      rw [hdx, Nat.zero_add]; exact hbd E hE'
  ·
    refine ⟨⟨?_, ?_, hxacc, harea⟩, RdOK.of_wr hEacc.1, trivial, trivial⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * a.x.img.us.length)
      rw [h15]; exact hka.1.2.1
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 56 8 (by omega))
  ·
    intro s hres
    have hr : s.regs.rax.toBitVec.toNat = (domMatchLv a.σ.store c.cv.lps usL a.a.args a.a.args.size a.a.args.size a.a.e 0 a.a.t).toNat := by
      have h2 := hres.1
      rw [show t.noMem.regs.rdi.toBitVec.toNat = a.a.e from hdi, show t.noMem.regs.rsi.toBitVec.toNat = a.a.t from hsi, show t.noMem.regs.rdx.toBitVec.toNat = 0 from hdx] at h2
      rw [hsz]; exact h2
    have hpost : (dmLvK W).pre a t.noMem ⊢ (dmLvK W).post a t.noMem s := by
      refine Entails.sepExists_right (domMatchLv a.σ.store c.cv.lps usL a.a.args a.a.args.size a.a.args.size a.a.e 0 a.a.t) (Entails.sepExists_right a.σ
        (Entails.sepExists_right a.x (Entails.sepExists_right a.φ ?_)))
      exact Entails.pure_right ⟨⟨lvH_ok hv hvl hfd, hr, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _,
        ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩, trivial⟩ (entails_refl _)
    exact fun hh hp => ⟨entails_trans (Entails.of_eq hsplit.symm) hpost hh hp, trivial⟩

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
