import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockTailDefs2
import ConLecheX86.F2.Prove.F11.Blk.TailS02
import ConLecheX86.F2.Prove.F11.Blk.TailZ2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G0.StripModel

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
  Frm Core presW HdrL MsUpTo NmUpTo MsNIdx RsUpTo CountsOK TlUpTo CpUpTo ClUpTo)

section Bridge

variable [XHost] (T : TierI) (nd : Nat)

def clEndG (a : IArgs T RbA) (ns : List Nat) (w : RbCut.W T) : G T where
  ns := ns
  hdr := w.hdr
  mw := w.mw
  rw := w.rw
  nw := w.nw
  nc := 0
  cs := memRegion (csA a) (24 * a.a.nC)
  σ := a.σ
  x := w.x
  φ := w.φ
  rt := rt5 a

/-- **THE BRIDGE, the facts**: RB's cut `clEnd` gives the tail's shared facts at `clEndG`. The record facts are
RB's verbatim; the model-state facts hold because the tail has not run (`Store.Ext` and `IGeom` reflexive, the
fuel and the room's top unchanged), and `KRep` / `KAcc` come from the entry's `args` / `acc`, which `Fx.ent`
carries. -/
theorem clEnd_tfx {a : IArgs T RbA} {t s : MachineData} {ns : List Nat} {w : RbCut.W T}
    (hpre : RbCut.ClPre T nd a t s a.a.nC ns w) : TFx T nd a t s (clEndG T a ns w) := by
  have hargs0 := hpre.ent.1
  have hacc0 := hpre.ent.2
  have hps := split_facts (a := a) (hargs0.2.2.1.1.2.2.2.2.1)
  have hra : IbRoomAcc a.S a.rt a.rl := hacc0.2.1
  have hrt : a.rt.toNat ≤ (rt5 a).toNat := by have := hpre.fit; omega
  exact
    {
      toFx := fx_entry hpre.toFx
      repG := hpre.rep
      geoG := hpre.geo
      kaccG := hpre.kacc
      φleG := hpre.φle
      split := hps.1
      tlen := hps.2.1
      rlen := hps.2.2
      rbx := hpre.rbx
      hdr := HdrN.of_hdrL hpre.hdr
      ms := hpre.ms
      nidx := hpre.nidx
      nm := hpre.nm
      rs := hpre.rs
      cnt := hpre.cnt
      tl := hpre.tl
      cp := hpre.cp
      cl := hpre.cl
      ext := Store.Ext.refl _
      ext_pk := hpre.φle_pk
      rooms := hpre.room
      racc := IbRoomAcc.mono hra hrt hpre.room.le2
      rtle := Nat.le_refl _ }

end Bridge

section Model

/-- **Member 0's former exists**: the split's TYPE list is as long as the header's `nT`, so `nT ≠ 0` gives a former at index 0. -/
theorem cvT0_some {bw : List (BitVec 64)} {top o : Nat} {block : List CInfoH}
    (h : F1.Decl.BlockAt bw top o block) (hnT : (bw.getD o 0#64).toNat % 2 ^ 16 ≠ 0) :
    ∃ cv, (RbCut.parts block).1[0]? = some cv := by
  have hl : (RbCut.parts block).1.length = (bw.getD o 0#64).toNat % 2 ^ 16 := (RbCut.parts_len h).1
  exact ⟨_, List.getElem?_eq_getElem (by omega)⟩

/-- **A node the store views is at a positive handle** (`Store.WF.span`: every entry lies in `[1, top)`), so
the machine's `0` for "none" is never a live node. -/
theorem live_pos {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) : 1 ≤ h :=
  (ConLecheX86.Prove.Store.handle_bounds hwf (ConLecheX86.Link.node?_of_viewE hv)).1

section Model1

variable {σ : Type} [IndCtx σ]

/-- **The body `ib_strip_pis_body` answers is a live expression node** when its argument is
(`StripModel.stripPis_ok`, `StripModel.stripP_body_view`, both proved). -/
theorem strip_body_live {s : σ} (hwf : (IndCtx.store s).WF) {k h : Handle}
    (hh : ((IndCtx.store s).viewE? h).isSome = true)
    {r : Option (List Handle × Handle)} {s' : σ}
    (hr : (stripPis k h : AM σ _) s = .ok (r, s'))
    {q : List Handle × Handle} (hq : r = some q) :
    ((IndCtx.store s).viewE? q.2).isSome = true := by
  rw [G0.StripModel.stripPis_ok hwf k h hh] at hr
  simp only [Except.ok.injEq, Prod.mk.injEq] at hr
  exact G0.StripModel.stripP_body_view hwf k hh (by rw [hr.1, hq])

/-- **`mSort` takes the `zeroLevel` arm when `rax = 0`.** `G0.bodyOr0 r = 0` forces `r = none`: a body would be
a live node and a live node's handle is positive. This is the `je ib_read_block__s0` of `rb20`. -/
theorem mSort_zero {s : σ} {ty : Handle} {nP nI0 : Nat}
    (hwf : (IndCtx.store s).WF) (hh : ((IndCtx.store s).viewE? ty).isSome = true)
    {r : Option (List Handle × Handle)}
    (hr : (stripPis (nP + nI0) ty : AM σ _) s = .ok (r, s))
    (h0 : G0.bodyOr0 r = 0) {h : Handle} {s' : σ}
    (hz : (zeroLevelF2 : AM σ Handle) s = .ok (h, s')) :
    (RbCut.mSort nP nI0 ty : AM σ Handle) s = .ok (h, s') := by
  cases hrc : r with
  | none =>
    simp only [RbCut.mSort]
    rw [RbCut.RbmAux.bind_run (hrc ▸ hr)]
    exact hz
  | some q =>
    exfalso
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (strip_body_live hwf hh hr hrc)
    have hp := live_pos hwf hv
    rw [hrc] at h0
    have h2 : q.2 = 0 := h0
    have h1 : 1 ≤ q.2 := hp
    simp only [Handle] at h1 h2
    omega

/-- **`mSort` answers the sort** when the body's node is one: the `cmpb $3` arm of `rb20`. -/
theorem mSort_sort {s : σ} {ty : Handle} {nP nI0 : Nat} {q : List Handle × Handle} {u : Handle}
    (hr : (stripPis (nP + nI0) ty : AM σ _) s = .ok (some q, s))
    (hv : (IndCtx.store s).viewE? q.2 = some (.sort u)) :
    (RbCut.mSort nP nI0 ty : AM σ Handle) s = .ok (u, s) := by
  have e : (RbCut.mSort nP nI0 ty : AM σ Handle) s =
      ((view q.2 : AM σ NodeE) >>= fun v => match v with
        | .sort s' => Pure.pure s' | _ => zeroLevelF2) s := by
    simp only [RbCut.mSort]; rw [RbCut.RbmAux.bind_run hr]; rfl
  rw [e, RbCut.RbmAux.bind_run (RbCut.view_run hv)]
  rfl

/-- **`mSort` takes the `zeroLevel` arm when the body's node is no sort**: the `jne ib_read_block__s0` arm. -/
theorem mSort_nosort {s : σ} {ty : Handle} {nP nI0 : Nat} {q : List Handle × Handle} {v : NodeE}
    (hr : (stripPis (nP + nI0) ty : AM σ _) s = .ok (some q, s))
    (hv : (IndCtx.store s).viewE? q.2 = some v) (hns : ∀ u, v ≠ .sort u)
    {h : Handle} {s' : σ} (hz : (zeroLevelF2 : AM σ Handle) s = .ok (h, s')) :
    (RbCut.mSort nP nI0 ty : AM σ Handle) s = .ok (h, s') := by
  have e : (RbCut.mSort nP nI0 ty : AM σ Handle) s =
      ((view q.2 : AM σ NodeE) >>= fun v => match v with
        | .sort s' => Pure.pure s' | _ => zeroLevelF2) s := by
    simp only [RbCut.mSort]; rw [RbCut.RbmAux.bind_run hr]; rfl
  rw [e, RbCut.RbmAux.bind_run (RbCut.view_run hv)]
  cases v <;> first | exact hz | exact absurd rfl (hns _)

end Model1

variable [XHost] (T : TierI)

/-- **Member 0's former** of a call of `ib_read_block`, from the entry's `BlockAt` and `nT ≠ 0` (`Fx.nT0`). -/
theorem cvT0 {a : IArgs T RbA} (hb : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block)
    (hnT : a.a.nT ≠ 0) : ∃ cv, (cvTs a)[0]? = some cv := cvT0_some hb hnT

/-- **Member `m`'s former is live** at the entry's state: its name a node that decodes, its type an expression
node, its level parameters name nodes (`RbLive`, which the entry's `args` carry). -/
theorem cvT_liveN {a : IArgs T RbA} (hb : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block)
    (hl : RbLive a.σ.store a.a) {m : Nat} {cv : CValH}
    (hm : (cvTs a)[m]? = some cv) : G2.CVLiveN a.σ.store cv := by
  obtain ⟨c, hcm, rfl⟩ := RbCut.mem_type hb (List.mem_of_getElem? hm)
  exact hl.cv c hcm

/-- **Member `m`'s type is a live expression node**, in the `IndCtx` spelling `stripPisBodyC.args` uses. -/
theorem cvT_viewE {a : IArgs T RbA} (hb : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block)
    (hl : RbLive a.σ.store a.a) {m : Nat} {cv : CValH}
    (hm : (cvTs a)[m]? = some cv) :
    ((@IndCtx.store RState T.I a.σ).viewE? cv.type).isSome = true := by
  rw [T.store_eq]; exact (cvT_liveN T hb hl hm).1.2

end Model

section ArenaRead

end ArenaRead

theorem rbz_liveL {st : Store} (hwf : st.WF) {h u : Handle} (hv : st.viewE? h = some (.sort u)) :
    Leaf.LiveL st u := by
  have hn : st.node? h = some (.e (.sort u)) := ConLecheX86.Prove.F11.node_of_viewE hv
  have hk := hwf.kids_lt hn
  have hd : (st.decodeE h).isSome := hwf.decodes_of_node hn
  rw [ConLecheX86.Link.decodeE_view_lt hv hk] at hd
  cases hl : st.viewL? u with
  | none =>
    have hz : st.decodeL u = none := by rw [Store.decodeL.eq_def]; simp [hl]
    simp [hz] at hd
  | some _ => simp [Leaf.LiveL, hl]

section Move

variable [XHost] (T : TierI) (nd : Nat)

/-- **`TFx` moves to any state that agrees on the six fields the cut reads.** -/
theorem tfx_state {a : IArgs T RbA} {t s s' : MachineData} {g : G T} (h : TFx T nd a t s g)
    (hsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hbx : s'.regs.rbx = s.regs.rbx)
    (hdf : s'.df = false) (hk : Kept t s') : TFx T nd a t s' g :=
  { h with
    sp := by rw [hsp]; exact h.sp
    r14 := by rw [h14]; exact h.r14
    r15 := by rw [h15]; exact h.r15
    df := hdf
    kept := hk
    rbx := by rw [hbx]; exact h.rbx }

theorem clEnd_z_pre {a : IArgs T RbA} {t s : MachineData} {ns : List Nat} {w : RbCut.W T}
    (hpre : RbCut.ClPre T nd a t s a.a.nC ns w)
    {cv0 : CValH} (hcv0 : (cvTs a)[0]? = some cv0)
    {q : List Handle × Handle} {u : Handle}
    (hr : (@stripPis RState T.I (a.a.nPd + ns.headD 0) cv0.type) a.σ = .ok (some q, a.σ))
    (hv : a.σ.store.viewE? q.2 = some (.sort u))
    {v32 : BitVec 32} (hv32 : v32.toNat = u)
    {s' : MachineData} (hsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hbx : s'.regs.rbx = s.regs.rbx)
    (hdf : s'.df = false) (hk : Kept t s') :
    Pz T nd a t s'
      { clEndG T a ns w with
          hdr := w.hdr.set 2 (X86WP.Heap.putW (w.hdr.getD 2 0#64) 4 Width.W32 v32) } u := by
  have h0 := clEnd_tfx T nd hpre
  have hwf : a.σ.store.WF := h0.rep.1.wf
  have hl : w.hdr.length = 9 := h0.hdr.len
  have hvI : (@IndCtx.store RState T.I a.σ).viewE? q.2 = some (.sort u) := by rw [T.store_eq]; exact hv
  exact
    { tfx_state T nd h0 hsp h14 h15 hbx hdf hk with
      hdr := hdrN_setW 2 (Or.inl rfl) v32 h0.hdr
      nc0 := rfl
      cs := rfl
      sort := by
        show (hi32 (w.hdr.set 2 (X86WP.Heap.putW (w.hdr.getD 2 0#64) 4 Width.W32 v32)) 2).toNat = u
        rw [hi32_setW w.hdr 2 v32 (by omega)]
        exact hv32
      run := fun cv hcv => by
        have hcc : cv = cv0 := by rw [hcv0] at hcv; exact (Option.some.inj hcv).symm
        rw [hcc]
        exact @mSort_sort RState T.I a.σ cv0.type a.a.nPd (ns.headD 0) q u hr hvI
      live := rbz_liveL hwf hv
      rt := rfl }

end Move

section Lemma

variable [XHost] (T : TierI)

inductive CCut | clEnd

/-- The cut table of `clEnd_runs`: RB's cut `clEnd`, verbatim. -/
def ccuts (nd : Nat) (a : IArgs T RbA) (t : MachineData) (ra : Int64) (R : SepProp) (ns : List Nat)
    (w : RbCut.W T) : Cuts CCut where
  lab | .clEnd => "ib_read_block__cl_end"
  pre | .clEnd => fun s => RbCut.ClPre T nd a t s a.a.nC ns w
  mem | .clEnd => fun s => SepProp.Satisfies (RbCut.memR T nd a t ra R s w)
  meas | .clEnd => fun _ => 1

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem r_clEnd {k nd : Nat} (hk : XInfixAt RbCode.code k) (hnd : 64 ≤ nd)
    (hsp : (@G0.stripPisBodyC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hz : (Leaf.mkLZeroK T nd).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hlv : (lvlEquivK T nd).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hpl : (Leaf.paramLevelsG T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hcg : (@ctorGroupsC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_ctor_groups"))
    (hle : F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hlh : F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (han : (mkNAnonT T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    (a : IArgs T RbA) (hrun : RunSpec T.I a.a.nPd a.a.block)
    (R : SepProp) (ra : Int64) (t : MachineData) (ns : List Nat) (w : RbCut.W T) :
    (ccuts T nd a t ra R ns w).Region (Tgt T nd a R ra t) .clEnd := by
  xenter hk
  have hfx : Fx T nd a t s w.x w.φ := hpre.toFx
  have hbx : s.regs.rbx.toBitVec = hA a := hpre.rbx
  have hargs0 := hfx.ent.1
  have hacc0 := hfx.ent.2
  have hroom : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hacc0.2.1.2.2.2
  have harea : StackArea a.lo t.regs.rsp.toBitVec := hacc0.2.2.2
  have hfit := hfx.fit
  have hhl : w.hdr.length = 9 := hpre.hdr.len
  have hml : w.mw.length = 5 * a.a.nT := hpre.ms.1
  have hrt := a.rt.isLt
  have hrl := a.rl.isLt
  have hle2 : (rt5 a).toNat ≤ a.rl.toNat := hfx.room.le2
  have hrdH : RdOK s.regs.rbx.toBitVec (8 * w.hdr.length) := by
    rw [hbx]
    exact RdOK.within_wr hroom (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
  have hwrH : WrOK s.regs.rbx.toBitVec (8 * w.hdr.length) := by
    rw [hbx]
    exact WrOK.within hroom (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
  have hrdM : RdOK (msA a) (8 * w.mw.length) :=
    RdOK.within_wr hroom (by
      rw [show (msA a - a.rt) = 72#64 by show a.rt + 72#64 - a.rt = _; bv_omega]
      simp only [BitVec.toNat_ofNat]; omega)
  have hlo := a.lo.isLt
  have hsl := s.regs.rsp.toBitVec.isLt
  have hneed : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hargs0.2.2.2.2.2.2.1
  have hmod : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
    rw [hfx.sp]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have h72 : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 72 := by omega
  have hrdS : RdOK s.regs.rsp.toBitVec 80 := by
    refine RdOK.within_wr harea.2.2 ?_
    rw [BitVec.toNat_sub]
    omega
  simp only [RbCut.memR, RbCut.MemL, RbCut.Frm, RbCut.Core, RbCut.RecsR]
  rw [← hbx]
  xstep
  rw [hpre.hdr.ms]
  have hnT0 : a.a.nT ≠ 0 := hfx.nT0
  have hmlen : 1 < w.mw.length := by rw [hml]; omega
  xrun hk stops ["ib_read_block__s0", "ib_read_block__z"]
  have h14s : s.regs.r14.toBitVec = a.S := by rw [hpre.r14]; exact hargs0.1
  have h15s : s.regs.r15.toBitVec = a.B := by rw [hpre.r15]; exact hargs0.2.1
  have hreg0 := hargs0.2.2.1.1
  obtain ⟨cv0, hcv0⟩ := cvT0 T hreg0.2.2.2.2.1 hnT0
  have hrep : KRep T.V a.fe w.x a.σ := hfx.rep
  have hka : KAcc T.V a.S a.B w.x := hfx.kacc
  have hlive : RbLive a.σ.store a.a := hreg0.2.2.2.2.2.2.2
  have hms0 := hpre.ms.2 0 cv0 (by omega) hcv0
  have hzx : ∀ x : BitVec 32, (BitVec.setWidth 64 x).toNat = x.toNat := fun x => by
    rw [BitVec.toNat_setWidth]; have := x.isLt; omega
  have hty0 : (BitVec.setWidth 32 (w.mw.getD 0 0#64 >>> 32)).toNat = cv0.type := by
    have h := hms0.type; simp only [Nat.mul_zero] at h; exact h
  have hrsi : (BitVec.setWidth 64 (BitVec.setWidth 32 (w.mw.getD 0 0#64 >>> 32))).toNat = cv0.type := by
    rw [hzx]; exact hty0
  have hnidx : (hi32 w.mw 1).toNat = ns.headD 0 := by
    have h := hpre.nidx 0 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add] at h
    rw [h]
    cases ns with
    | nil => rfl
    | cons n ns' => rfl
  have hnPd : a.a.nPd < 2 ^ 32 := hreg0.2.2.2.1
  have hrdi : (BitVec.ofNat 64 a.a.nPd +
      BitVec.setWidth 64 (BitVec.setWidth 32 (w.mw.getD 1 0#64 >>> 32))).toNat = a.a.nPd + ns.headD 0 := by
    rw [BitVec.toNat_add, hzx, BitVec.toNat_ofNat]
    have hb := (BitVec.setWidth 32 (w.mw.getD 1 0#64 >>> 32)).isLt
    rw [show (BitVec.setWidth 32 (w.mw.getD 1 0#64 >>> 32)).toNat = ns.headD 0 from hnidx] at hb ⊢
    omega
  xcallHe hsp with (⟨a.σ, w.x.img, rt5 a⟩ : G0.BArgs RState) (frame := Fsp)
  case hd => decide
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; exact rsp_al hfx
  case hdf => show s.df = false; exact hfx.df
  case hstk => show StackAt 0 (s.regs.rsp.toBitVec - 8#64); exact stk_at hfx (Nat.zero_le _)
  case hend => intro _ _ _ hends _; exact hends.elim
  case hmem =>
    rw [memRegion_split_below (lo := a.lo) (r := s.regs.rsp.toBitVec) (n := 8) (by omega)]
    simp only [G0.stripPisBodyC, G0.stripBodyC, G0.BCells, G0.Arena, callEntry, MachineData.noMem,
      Reg64s.get64, Reg64s.set64, KCells, ConLecheX86.Prove.Store.StoreCells2, IbRoom, memRegion_zero]
    rw [h14s, h15s]
    xent
  case hargs =>
    simp only [G0.stripPisBodyC, G0.stripBodyC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨by rw [T.store_eq]; exact hrep.1.wf2, by rw [T.store_eq]; exact hrep.1.arena⟩, ?_⟩
    rw [hrsi]
    exact cvT_viewE T hreg0.2.2.2.2.1 hlive hcv0
  case hacc =>
    simp only [G0.stripPisBodyC, G0.stripBodyC, G0.ArenaAcc, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [h14s, h15s]
    exact ⟨RdOK.of_wr hka.1.2.1, RdOK.of_wr hacc0.2.1.2.1⟩
  case hret =>
    intro s1 hres
    simp only [G0.stripPisBodyC, G0.stripBodyC, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64] at hres
    obtain ⟨r, hr, hrax⟩ := hres
    rw [hrdi, hrsi] at hr
    have hwf : a.σ.store.WF := hrep.1.wf
    have hwfI : (@IndCtx.store RState T.I a.σ).WF := by rw [T.store_eq]; exact hwf
    have hao : ConLecheX86.Prove.Store.ArenaOK2 a.σ.store w.x.img.us := hrep.1.arena
    have hviewE : ((@IndCtx.store RState T.I a.σ).viewE? cv0.type).isSome = true :=
      cvT_viewE T hreg0.2.2.2.2.1 hlive hcv0
    have hrdA : RdOK a.B (4 * w.x.img.us.length) := RdOK.of_wr hka.1.2.1
    have hnos : G0.bodyOr0 r = 0 → ∀ cv, (cvTs a)[0]? = some cv → ∀ (h : Handle) (σ' : RState),
        (@zeroLevelF2 RState T.I) a.σ = .ok (h, σ') →
        (@RbCut.mSort RState T.I a.a.nPd (ns.headD 0) cv.type) a.σ = .ok (h, σ') := by
      intro h0 cv hcv h' σ'' hz'
      have hcc : cv = cv0 := by rw [hcv0] at hcv; exact (Option.some.inj hcv).symm
      rw [hcc]
      exact @mSort_zero RState T.I a.σ cv0.type a.a.nPd (ns.headD 0) hwfI hviewE r hr h0 h' σ'' hz'
    have hbody : ∀ q, r = some q → ((@IndCtx.store RState T.I a.σ).viewE? q.2).isSome = true :=
      fun q hq => @strip_body_live RState T.I a.σ hwfI (a.a.nPd + ns.headD 0) cv0.type hviewE r a.σ hr q hq
    have hrA' : RdOK s.regs.r15.toBitVec (4 * w.x.img.us.length) := by rw [h15s]; exact hrdA
    rcases r with _ | q
    ·
      have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrax]; rfl)
      have h0i : s1.regs.rax = (0 : UInt64) := UInt64.toBitVec_inj.mp (by rw [h0]; rfl)
      simp only [G0.stripPisBodyC, G0.stripBodyC, G0.BCells, G0.Arena, callEntry, afterCall,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have hb20 : XInfixAt RbCode.rb20 (k + 194) :=
        X86WP.Loop.infix_right_at
          (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
            (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
            (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
            (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left hk))))))))))))
          (by simp only [List.length_append]; rfl)
      rw [h0i]
      refine X86WP.Loop.nil_goto_at hb20 rfl ?_
      xstep 1
      simp only [show BitVec.setWidth 32 (UInt64.toBitVec 0) = 0#32 from rfl]
      xstep
      refine exit_runs (fun m hm => runs_trans
        (s0_runs T (by rw [← RbCode.code_eq_text]; exact hk) hnd hz hlv hpl hcg hle hlh han hrun
          (g := clEndG T a ns w)
          { (clEnd_tfx T nd hpre) with
              df := rfl
              same := ⟨rfl, rfl⟩
              nc0 := rfl
              cs := rfl
              nosort := hnos rfl } ?_)
        (fun st hst => Runs.done (Or.inl hst)))
      rw [h14s, h15s, hbx] at hm
      simp only [clEndG, TMem, Frm, Core, KCells, ConLecheX86.Prove.Store.StoreCells2, IbRoom,
        Nat.sub_self, memRegion_zero, sepConj_emp]
      rw [memRegion_split_below (lo := a.lo) (r := s.regs.rsp.toBitVec) (n := 8) (by omega)]
      xsep hm
    ·
      have hvs : ((@IndCtx.store RState T.I a.σ).viewE? q.2).isSome = true := hbody q rfl
      rw [T.store_eq] at hvs
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hvs
      obtain ⟨h1, hspan⟩ := ConLecheX86.F2.Prove.F11.viewE_span hrep.1.wf2 hao hv
      have htag := ConLecheX86.F2.Prove.F11.viewE_tag hao hv
      have hrq : s1.regs.rax.toBitVec.toNat = q.2 := hrax
      have hja : s1.regs.rax.toBitVec.toNat < w.x.img.us.length ∧
          s1.regs.rax.toBitVec.toNat + 3 ≤ w.x.img.us.length ∧ 1 ≤ s1.regs.rax.toBitVec.toNat := by
        have hw : 3 ≤ (Node.e v).units := by
          have := ConLecheX86.Prove.F11.words_e_ge v
          unfold Node.units; split <;> omega
        simp only [Handle] at h1 hspan hrq ⊢
        omega
      obtain ⟨hj0, hj1, hj2⟩ := hja
      have hsw := RbCut.sort_word hwf hao hv
      have h32 : s1.regs.rax.toBitVec.toNat < 2 ^ 32 := by
        have hc : w.x.img.us.length ≤ 2 ^ 32 := by rw [hao.len]; exact hwf.cap_le
        omega
      have hvI : (@IndCtx.store RState T.I a.σ).viewE? q.2 = some v := by rw [T.store_eq]; exact hv
      have hb20 : XInfixAt RbCode.rb20 (k + 194) :=
        X86WP.Loop.infix_right_at
          (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
            (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
            (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
            (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left hk))))))))))))
          (by simp only [List.length_append]; rfl)
      refine X86WP.Loop.nil_goto_at hb20 rfl ?_
      simp only [G0.stripPisBodyC, G0.stripBodyC, G0.BCells, G0.Arena, callEntry, afterCall,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xstep
      ·
        exfalso
        rename_i haf hz0
        have hmod : s1.regs.rax.toBitVec.toNat % 2 ^ 32 = 0 := by
          have he := congrArg BitVec.toNat hz0
          simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] using he
        omega
      ·
        rename_i haf hne0 hne3
        have hnotag : ¬((w.x.img.us.getD q.2 0#32).toNat % 256 = 3) := by
          intro h3
          have he : BitVec.setWidth 8 (w.x.img.us.getD s1.regs.rax.toBitVec.toNat 0#32) = 3#8 := by
            rw [hrq]
            apply BitVec.eq_of_toNat_eq
            simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] using h3
          rw [he] at hne3
          simp at hne3
        refine exit_runs (fun m hm => runs_trans
          (s0_runs T (by rw [← RbCode.code_eq_text]; exact hk) hnd hz hlv hpl hcg hle hlh han hrun
            (g := clEndG T a ns w)
            { (clEnd_tfx T nd hpre) with
                df := rfl
                same := ⟨rfl, rfl⟩
                nc0 := rfl
                cs := rfl
                nosort := fun cv hcv h' σ'' hz' => by
                  have hcc : cv = cv0 := by rw [hcv0] at hcv; exact (Option.some.inj hcv).symm
                  rw [hcc]
                  refine @mSort_nosort RState T.I a.σ cv0.type a.a.nPd (ns.headD 0) q v hr hvI ?_ h' σ'' hz'
                  intro uu huu
                  exact absurd (hsw.1.mpr ⟨uu, huu⟩) hnotag } ?_)
          (fun st hst => Runs.done (Or.inl hst)))
        rw [h14s, h15s, hbx] at hm
        simp only [clEndG, TMem, Frm, Core, KCells, ConLecheX86.Prove.Store.StoreCells2, IbRoom,
          Nat.sub_self, memRegion_zero, sepConj_emp]
        rw [memRegion_split_below (lo := a.lo) (r := s.regs.rsp.toBitVec) (n := 8) (by omega)]
        xsep hm
      ·
        rename_i haf hne0 heq3
        have htag3 : (w.x.img.us.getD q.2 0#32).toNat % 256 = 3 := by
          have he := congrArg BitVec.toNat heq3
          rw [← hrq]
          simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] using he
        obtain ⟨uu, rfl⟩ := hsw.1.mp htag3
        have hlvl : (w.x.img.us.getD (q.2 + 2) 0#32).toNat = uu := hsw.2 uu rfl
        rw [hrq]
        refine exit_runs (fun m hm => runs_trans
          (z_runs T (by rw [← RbCode.code_eq_text]; exact hk) hnd hz hlv hpl hcg hle hlh han hrun
            (g := { clEndG T a ns w with
                      hdr := w.hdr.set 2 (X86WP.Heap.putW (w.hdr.getD 2 0#64) 4 Width.W32
                        (w.x.img.us.getD (q.2 + 2) 0#32)) })
            (sv := uu)
            (clEnd_z_pre T nd hpre hcv0 hr hv (v32 := w.x.img.us.getD (q.2 + 2) 0#32) hlvl
              rfl rfl rfl rfl rfl (clEnd_tfx T nd hpre).kept) ?_)
          (fun st hst => Runs.done (Or.inl hst)))
        rw [h14s, h15s, hbx] at hm
        simp only [clEndG, TMem, Frm, Core, KCells, ConLecheX86.Prove.Store.StoreCells2, IbRoom,
          Nat.sub_self, memRegion_zero, sepConj_emp]
        rw [memRegion_split_below (lo := a.lo) (r := s.regs.rsp.toBitVec) (n := 8) (by omega)]
        xsep hm

theorem clEnd_runs {k nd : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_read_block k) (hnd : 64 ≤ nd)
    (hsp : (@G0.stripPisBodyC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hz : (Leaf.mkLZeroK T nd).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hlv : (lvlEquivK T nd).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hpl : (Leaf.paramLevelsG T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hcg : (@ctorGroupsC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_ctor_groups"))
    (hle : F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hlh : F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (han : (mkNAnonT T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    {a : IArgs T RbA} (hrun : RunSpec T.I a.a.nPd a.a.block)
    {R : SepProp} {ra : Int64} {t s : MachineData} {ns : List Nat} {w : RbCut.W T}
    (hpre : RbCut.ClPre T nd a t s a.a.nC ns w)
    (hmem : SepProp.Satisfies (RbCut.memR T nd a t ra R s w) s.dmem) :
    Runs (Kraken.Labels.label! "ib_read_block__cl_end") s (Tgt T nd a R ra t) := by
  rw [← RbCode.code_eq_text] at hk
  exact (ccuts T nd a t ra R ns w).runs_label
    (fun | .clEnd => r_clEnd T hk hnd hsp hz hlv hpl hcg hle hlh han a hrun R ra t ns w)
    .clEnd rfl hpre hmem

end Lemma

end ConLecheX86.F2.Prove.F11.Blk.RbTail
