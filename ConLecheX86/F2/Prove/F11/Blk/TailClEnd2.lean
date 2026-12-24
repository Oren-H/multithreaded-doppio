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

def ccuts (nd : Nat) (a : IArgs T RbA) (t : MachineData) (ra : Int64) (R : SepProp) (ns : List Nat)
    (w : RbCut.W T) : Cuts CCut where
  lab | .clEnd => "ib_read_block__cl_end"
  pre | .clEnd => fun s => RbCut.ClPre T nd a t s a.a.nC ns w
  mem | .clEnd => fun s => SepProp.Satisfies (RbCut.memR T nd a t ra R s w)
  meas | .clEnd => fun _ => 1

end Lemma

end ConLecheX86.F2.Prove.F11.Blk.RbTail
