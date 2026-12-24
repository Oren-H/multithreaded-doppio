import ConLecheX86.Prove.F5.InstLiftGoRBvar
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F5.InstLiftGoStep
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.InstLift.Go
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.F5.InstLift

macro "letR_af" : tactic => `(tactic| (repeat (first | exact il_af_base _ | refine il_af_cons ?_)))

/-- The callee's room of a call made at `r` (five words pushed below the entry's `r + 40`): its return cell and the
rest of `inst_lift_go`'s reservation `dd` below it (`dd - 48` bytes: a recursive call's reservation; a maker's `mk`
by `Contract.Meets.mono_room`). -/
theorem letR_room (r : BitVec 64) {dd : Nat} (h : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 40#64 - BitVec.ofNat 64 dd) (dd - 40) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) := by
  have e1 : r + 40#64 - BitVec.ofNat 64 dd = r - BitVec.ofNat 64 (dd - 40) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [e1, il_top8 (q := r) (by lia) (by lia), show dd - 40 - 8 = dd - 48 by lia]

/-- The callee's stack `d` at `r - j` lies in a reservation `dd ≥ j + d` at `r`. -/
theorem letR_stk [XHost] {dd j d : Nat} {r : BitVec 64} (h : StackAt dd r) (hj : j + d ≤ dd)
    (hd : dd < 2 ^ 64) :
    StackAt d (r - BitVec.ofNat 64 j) := by
  have e : (r - BitVec.ofNat 64 j - BitVec.ofNat 64 d - (r - BitVec.ofNat 64 dd)).toNat = dd - j - d := by
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  exact ⟨h.1.within (by rw [e]; lia), h.2.within (by rw [e]; lia)⟩

/-- The words of a viewed letE node in any image grown from the image of its store: word 1 (units `h + 2`, `h + 3`)
packs `ty v`, word 3 (units `h + 6`, `h + 7`) packs `b 0`, all eight units inside the arena. -/
theorem letR_words {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    {h ty v b : Nat} (hv : st.viewE? h = some (.letE ty v b)) :
    u64At img'.us (h + 2) = pack ty v ∧ u64At img'.us (h + 6) = pack b 0 ∧ h + 8 ≤ img'.us.length ∧
      h < 2 ^ 32 := by
  obtain ⟨-, hf, hlen, h32⟩ := Walk.LiftGo.node_words hok hv
  have hn : st.node? h = some (.e (.letE ty v b)) := ConLecheX86.Link.node?_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have hsp := (hok.wf2.span h ent hent).2
  rw [hev] at hsp
  simp only [Node.units, Node.small, Node.words, Handle, Bool.false_eq_true, ↓reduceIte, Nat.reduceMul] at hsp hlen h32
  have htop := hok.top
  obtain ⟨f1, f3⟩ := hf
  refine ⟨?_, ?_, by rw [hg.len]; exact hlen, h32⟩
  · unfold u64At at f1 ⊢
    rw [hg.old (h + 2) (by lia), hg.old (h + 2 + 1) (by lia)]; exact f1
  · unfold u64At at f3 ⊢
    rw [hg.old (h + 6) (by lia), hg.old (h + 6 + 1) (by lia)]; exact f3

/-- The three children of a viewed letE node as the text reads them (`movl 8/12/24(%r15,%rbx,4)`: units `r + 2`,
`r + 3`, `r + 6` of the node `r = h`), in any image grown from the image of its store; the node's eight units inside
the arena; the children below `2^32`. -/
theorem il_let_units {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    {h ty v b : Nat} (hv : st.viewE? h = some (.letE ty v b)) {r : Nat} (hr : r = h) :
    img'.us.getD (r + 2) 0 = BitVec.ofNat 32 ty ∧ img'.us.getD (r + 3) 0 = BitVec.ofNat 32 v ∧
      img'.us.getD (r + 6) 0 = BitVec.ofNat 32 b ∧ r + 8 ≤ img'.us.length ∧
      @LT.lt Nat instLTNat ty (2 ^ 32) ∧ @LT.lt Nat instLTNat v (2 ^ 32) ∧ @LT.lt Nat instLTNat b (2 ^ 32) := by
  subst hr
  obtain ⟨w1, w3, hlen, h32⟩ := letR_words hok hg hv
  have hk3 := il_kids_lt hok.wf hv
  simp only [Node.kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk3
  obtain ⟨kt, kv, kb⟩ := hk3
  have ht32 : ty < 2 ^ 32 := by simp only [Handle] at kt h32 ⊢; lia
  have hv32 : v < 2 ^ 32 := by simp only [Handle] at kv h32 ⊢; lia
  have hb32 : b < 2 ^ 32 := by simp only [Handle] at kb h32 ⊢; lia
  obtain ⟨u2, u3⟩ := u64At_pack w1 ht32 hv32
  obtain ⟨u6, -⟩ := u64At_pack w3 hb32 (by decide)
  exact ⟨u2, u3, u6, hlen, ht32, hv32, hb32⟩

/-- The text's `shlq $32, %rdi; orq %rdi, %r12` with both halves below `2^32`. -/
theorem letR_or (a b : BitVec 64) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a ||| b <<< 32).toNat = a.toNat + b.toNat * 2 ^ 32 := by
  rw [BitVec.or_comm, LiftGo.key_or ha hb]
  simp only [liftKey, BitVec.toNat_ofNat]
  lia

/-- The rest of the grant at `inst_lift_go__let` (`r` = the cut's `rsp`, the entry's `rsp - 16`): the three cells
the arm pushes and the rest of the reservation below them. -/
theorem letR_split (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 16#64 - BitVec.ofNat 64 dd) (dd - 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        memRegion (r + 16#64 - BitVec.ofNat 64 dd) (dd - 40))) := by
  have ea : r + 16#64 - BitVec.ofNat 64 dd = r - BitVec.ofNat 64 (dd - 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  have eb : r - 24#64 - BitVec.ofNat 64 (dd - 16 - 8 - 8 - 8) = r - BitVec.ofNat 64 (dd - 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea, region_top_split (n := 8) (by lia) (by lia), show r - BitVec.ofNat 64 8 = r - 8#64 from rfl,
    region_top_split (r := r - 8#64) (n := 8) (by lia) (by lia), show r - 8#64 - 8#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r - 16#64) (n := 8) (by lia) (by lia), show r - 16#64 - 8#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    eb, show dd - 16 - 8 - 8 - 8 = dd - 40 by lia]

/-- The rest of the reservation below the five words, as a call made at `r - 24` holds it (`r` = the entry's
`rsp - 16`): the callee's return cell and the `dd - 48` bytes below it. -/
theorem letR_join (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 16#64 - BitVec.ofNat 64 dd) (dd - 40) =
      memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) := by
  have ea : r + 16#64 - BitVec.ofNat 64 dd = r - 24#64 - BitVec.ofNat 64 (dd - 40) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea, region_top_split (n := 8) (by lia) (by lia), show r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show dd - 40 - 8 = dd - 48 by lia]

variable [XHost]

/-! ## The four regions -/

set_option maxHeartbeats 4000000 in
/-- **The region of `inst_lift_go__let_b`**: `st_mk_let(ty', v', b')` and the jump to `inst_lift_go__out`. -/
theorem r_letB {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) (V : Tables2) (mk dd : Nat) (x : GoArgs V) (pl : BitVec 64)
    (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd)
    (ty v b ty' v' : Nat) (st1 st2 : Store) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutW V mk dd x R ra t)
      (.letB ty v b ty' v' st1 st2 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, hv, hc1, hr1, hr2, h12, hr3, hb32, hx1, hx2,
    hd1, hd2, hty32, hv32, hls⟩ := hpre
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have h48 : 48 + mk ≤ dd := by lia
  have hmk := Contract.Meets.mono_room cal.lett (d' := dd - 48) (by lia) (by lia)
  simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letR_room _ (by lia) hd64]
  have e_ty : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat = ty' := by
    simp only [BitVec.toNat_setWidth]; rw [h12]; lia
  have e_v : (s.regs.r12.toBitVec >>> 32).toNat = v' := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h12]; lia
  have e_b : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = s.regs.rdi.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  have hwf := hiok.wf
  have hvs0 : VsOK x.st x.vs := il_vsOK hcs
  obtain ⟨hkt, hkv, hkb⟩ := kids_letE hwf hv
  obtain ⟨hwf1, hXa, -⟩ := ilwE_grows' hwf hvs0 hkt hr1
  obtain ⟨hwf2, hXb, -⟩ := ilwE_grows' hwf1 (hvs0.mono hXa) (isSome_ext hXa hkv) hr2
  obtain ⟨-, -, hd3⟩ := ilwE_grows' hwf2 (hvs0.mono (Ext.trans hXa hXb))
    (isSome_ext (Ext.trans hXa hXb) hkb) hr3
  have hstk' : StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact letR_stk hstk (by lia) hd64
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    rw [h14, h15]; exact StoreAcc2.of_grow hacc hls.grow
  as_aux_lemma =>
    xrun hk
    xcallHe hmk with (⟨ls.st, ls.img, ls.vi⟩ : MkArgs2 V) (frame := Fc)
    case Fc =>
      exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec)) ∗
        ((ILCells s.regs.r14.toBitVec x.lim ls.gen x.wbase ls.ws ∗
          ILRange s.regs.r14.toBitVec x.top x.cs) ∗ R))
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, ILCells, ILRange,
        StoreCells2, HotCellsApp2, HotCells]
      xent
    case hal => exact hal'
    case hdf => exact hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e_ty, e_v, e_b]
      exact ⟨hls.img, hls.vok, hd1, hd2, hd3⟩
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hsacc, by rw [h14]; exact hls.vacc, trivial⟩
    case hstk => exact hstk'
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨ha, -, he14, he15, hedf, hek⟩ := hends
      exact Runs.done (Or.inl (il_go_end ⟨Or.inr (Or.inr ha), he14.trans h14, he15.trans h15, hedf,
        kept_trans hkept hek⟩ (ig_any_absorb (ig_any_absorb (ig_any_absorb hm'))) (SepProp.entails_refl _)))
    case hret =>
      intro s' _
      simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2]
      refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' => ig_wpS_pure fun hφ => ?_
      obtain ⟨hmkr, hok', hvok', hva', hgr, -⟩ := hφ
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hmkr hva'
      rw [e_ty, e_v, e_b] at hmkr
      have hk3 := il_kids_lt hwf hv
      simp only [Node.kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk3
      have hlw : ilw x.vs (hOf t) (cOf t) x.st = some (s'.regs.rax.toBitVec.toNat, st') := by
        rw [il_letE_run hv hk3.1 hk3.2.1 hk3.2.2 hc1 hr1 hr2 hr3]; exact hmkr
      obtain ⟨et, het⟩ := Option.isSome_iff_exists.1 hd1
      obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.1 hd2
      obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.1 hd3
      obtain ⟨-, hXm, hdec⟩ := ConLecheX86.Link.mkLetE2_spec hls.img.wf het hev heb hmkr
      have hdec' : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
      have h32 := (MkApp.kid_facts2 hok' hdec').2.2
      have hls' := LS.OK.after_mk hls (hls.vsOK hvs0) hXm hok' hvok' (by rw [← h14]; exact hva') hgr
      xrun hk
      xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', vi', ls.gen, ls.ws⟩)
      · exact ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
          hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hlw, rfl, h32, hls'⟩
      · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letR_room _ (by lia) hd64]
        simp only [StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange] at hm
        xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region of `inst_lift_go__let_v`**: the pack into `r12`, the body child at the cursor + 1 (cut or
visited; at the depth `satLbr` by `inst_lift_go_e`), then `inst_lift_go__let_b`. -/
theorem r_letV {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) (V : Tables2) (mk dd : Nat) (x : GoArgs V) (pl : BitVec 64)
    (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd)
    (ty v b ty' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutW V mk dd x R ra t) (.letV ty v b ty' st1 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, hv, hr1, h12, hr2, hv32, hx1, hd1, hls⟩ := hpre
  have hwf := hiok.wf
  have hvs0 : VsOK x.st x.vs := il_vsOK hcs
  obtain ⟨hkt, hkv, hkb⟩ := kids_letE hwf hv
  obtain ⟨hwf1, hXa, -⟩ := ilwE_grows' hwf hvs0 hkt hr1
  obtain ⟨-, -, hdv'⟩ := ilwE_grows' hwf1 (hvs0.mono hXa) (isSome_ext hXa hkv) hr2
  have hdb := isSome_ext hls.ext hkb
  obtain ⟨vb, hvb⟩ := view_of_isSome hdb
  have hlbr := Walk.LiftGo.range_half hls.img hvb
  have hb32 := MkApp.kid_facts2 hls.img hdb
  have hty32 := (MkApp.kid_facts2 hls.img hd1).2.2
  obtain ⟨-, -, hu6, hlen8, -, -, hb32'⟩ := il_let_units hiok hls.grow hv hbx
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : 48 ≤ dd := by lia
  have h12' : (s.regs.r12.toBitVec ||| s.regs.rdi.toBitVec <<< 32).toNat =
      ty' + s.regs.rdi.toBitVec.toNat * 2 ^ 32 := by
    rw [letR_or _ _ (by lia) hv32, h12]
  have hj6 : s.regs.rbx.toBitVec.toNat + 6 < ls.img.us.length := by lia
  have hrdi : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = b :=
    unit_val hu6 hb32'
  have hjb : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat <
      ls.img.us.length := by rw [hrdi]; lia
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD
      (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat
      0#32 >>> 16)))).toNat = ls.st.lbr b := by
    rw [hrdi, rng64u]; exact hlbr
  have hrsi : (s.regs.rbp.toBitVec + 1#64).toNat = cOf t + 1 := by
    have hc' : cOf t < 65535 := hcc
    rw [BitVec.toNat_add, hbp]; simp only [BitVec.toNat_ofNat]; lia
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letR_room _ h48 hd64]
  as_aux_lemma =>
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := ls.img.us) (by xent) hwB (fun hU => ?_)
    obtain ⟨rk, ak⟩ := hU.unit s.regs.rbx.toBitVec 24 6 rfl hj6
    obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)) hjb
    xrun hk
    ·
      have hc1 : cOf t + 1 < satLbr := by
        have h := ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) 65535#64 = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hrsi] at h
        exact h
      have hle : ls.st.lbr b ≤ cOf t + 1 := by
        have h := ‹(s.regs.rbp.toBitVec + 1#64).ult _ = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
        rw [hlbrv, hrsi] at h
        exact h
      have hcT : lbrCut ls.st b (cOf t + 1) = true := by rw [LiftGo.cut_iff hc1]; exact decide_eq_true hle
      xcut (.letB ty v b ty' s.regs.rdi.toBitVec.toNat st1 ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hh32, hcc, hhd, hcut, hacc, hwA,
          hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, hv, hcc, hr1, hr2, h12', ?_, ?_,
          hx1, Ext.refl _, hd1, hdv', hty32, hv32, hls⟩
        · rw [hrdi]; exact ilwE_cut hcT
        · rw [hrdi]; exact hb32.2.2
      · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letR_room _ h48 hd64]
        xsep hm
    ·
      have hc1 : cOf t + 1 < satLbr := by
        have h := ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) 65535#64 = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hrsi] at h
        exact h
      have hlt : cOf t + 1 < ls.st.lbr b := by
        have h := ‹(s.regs.rbp.toBitVec + 1#64).ult _ = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hlbrv, hrsi] at h
        exact h
      have hcF : lbrCut ls.st b (cOf t + 1) = false := by
        rw [LiftGo.cut_iff hc1]; exact decide_eq_false (Nat.not_le.mpr hlt)
      refine wpS_callD ?htgt (cal.go h48) (x := (GoArgs.sub x ls)) (F := ?Fc) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case htgt => xtgt
      case Fc =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [instLiftGoC, GoArgs.sub, StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [instLiftGoC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [hrdi]; exact hb32.2.2, by rw [hrdi]; exact hdb,
          by rw [hrsi]; exact Or.inl hc1, by rw [hrdi, hrsi]; exact hcF, htop,
          fun cc hcm => isSome_ext hls.ext (hcs cc hcm), hls.len, hnw, hls.memo', hls.stamps, hlim, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [instLiftGoC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, ⟨hwA.1, hwA.2⟩, hracc⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letR_stk hstk (by lia) hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (il_go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by letR_af)))
      case hway =>
        intro m' ra' st hw
        exact Runs.done (Or.inl (Or.inr (LiftOwn.up (ls := ls) hw hls h48 hd64 h14 h15 hkept hsp hrdi hrsi (frame_down ht)
          (fun _ hx2 hw2 e => back_let3 hv hiok.wf hvs0 hcc hr1 hr2 hx2 hw2 hcF e))))
      case hret =>
        intro s' _
        refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' => ig_wpS_openE fun gen' =>
          ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
        simp only [GoArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc'
        simp only [GoArgs.sub] at hlive' hmemo' hgr' hst'
        rw [hrdi, hrsi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls (hls.vsOK hvs0) hdb hrun hok' hvok' hvacc' hgr' hlen'
          hmemo' hst' hlive'
        have hr32 := (MkApp.kid_facts2 hok' hdr).2.2
        simp only [GoArgs.sub, ILCells, ILRange, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.letB ty v b ty' s.regs.rdi.toBitVec.toNat st1 ls.st ⟨st', img', vi', gen', ws'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hh32, hcc, hhd, hcut, hacc, hwA,
            hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, hv, hcc, hr1, hr2, h12', ?_, ?_,
            Ext.trans hx1 hX, hX, isSome_ext hX hd1, isSome_ext hX hdv', hty32, hv32, hOK⟩
          · rw [ilwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letR_room _ h48 hd64]
          xsep hm
    ·
      have hce : cOf t + 1 = satLbr := by
        have h := ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) 65535#64 = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
        rw [hrsi] at h
        have h' : 65535 ≤ cOf t + 1 := h
        unfold satLbr at *
        lia
      have hcT : lbrCut ls.st b (cOf t + 1) = true := edge_cut (by lia) (edge_ne hlbrv ‹_›)
      xcut (.letB ty v b ty' s.regs.rdi.toBitVec.toNat st1 ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hh32, hcc, hhd, hcut, hacc, hwA,
          hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, hv, hcc, hr1, hr2, h12', ?_, ?_,
          hx1, Ext.refl _, hd1, hdv', hty32, hv32, hls⟩
        · rw [hrdi]; exact ilwE_cut hcT
        · rw [hrdi]; exact hb32.2.2
      · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letR_room _ h48 hd64]
        xsep hm
    ·
      have hce : cOf t + 1 = satLbr := by
        have h := ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) 65535#64 = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
        rw [hrsi] at h
        have h' : 65535 ≤ cOf t + 1 := h
        unfold satLbr at *
        lia
      have hcF : lbrCut ls.st b satLbr = false := edge_go (edge_eq hlbrv ‹_›)
      refine wpS_callD ?htgt (cal.edge h48) (x := (GoArgs.sub x ls)) (F := ?Fc) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case htgt => xtgt
      case Fc =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [instLiftGoEC, GoArgs.sub, StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [instLiftGoEC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [hrdi]; exact hb32.2.2, by rw [hrdi]; exact hdb,
          by rw [hrdi]; exact hcF, htop,
          fun cc hcm => isSome_ext hls.ext (hcs cc hcm), hls.len, hnw, hls.memo', hls.stamps, hlim, ?_, by have := cal.room; lia⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [instLiftGoEC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, ⟨hwA.1, hwA.2⟩, hracc⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letR_stk hstk (by lia) hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (il_go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by letR_af)))
      case hway =>
        intro m' ra' st hw
        exact Runs.done (Or.inl (Or.inr (LiftOwn.up (ls := ls) hw hls h48 hd64 h14 h15 hkept hsp hrdi rfl (frame_down ht)
          (fun _ hx2 hw2 e => back_let3 hv hiok.wf hvs0 hcc hr1 hr2 hx2 hw2 (by rw [hce]; exact hcF) (by rw [hce]; exact e)))))
      case hret =>
        intro s' _
        refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' => ig_wpS_openE fun gen' =>
          ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
        simp only [GoArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc'
        simp only [GoArgs.sub] at hlive' hmemo' hgr' hst'
        rw [hrdi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls (hls.vsOK hvs0) hdb hrun hok' hvok' hvacc' hgr' hlen'
          hmemo' hst' hlive'
        have hr32 := (MkApp.kid_facts2 hok' hdr).2.2
        simp only [GoArgs.sub, ILCells, ILRange, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.letB ty v b ty' s.regs.rdi.toBitVec.toNat st1 ls.st ⟨st', img', vi', gen', ws'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hh32, hcc, hhd, hcut, hacc, hwA,
            hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, hv, hcc, hr1, hr2, h12', ?_, ?_,
            Ext.trans hx1 hX, hX, isSome_ext hX hd1, isSome_ext hX hdv', hty32, hv32, hOK⟩
          · rw [hce, ilwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letR_room _ h48 hd64]
          xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region of `inst_lift_go__let_t`**: the value child `v` (the high half of word `h + 1`) at the cursor,
cut or visited, then `inst_lift_go__let_v`. -/
theorem r_letT {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) (V : Tables2) (mk dd : Nat) (x : GoArgs V) (pl : BitVec 64)
    (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd) (ty v b : Nat)
    (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutW V mk dd x R ra t) (.letT ty v b ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, hv, hr1, hty32, hls⟩ := hpre
  have hwf := hiok.wf
  have hvs0 : VsOK x.st x.vs := il_vsOK hcs
  obtain ⟨hkt, hkv, -⟩ := kids_letE hwf hv
  obtain ⟨-, -, hdt'⟩ := ilwE_grows' hwf hvs0 hkt hr1
  have hdv := isSome_ext hls.ext hkv
  obtain ⟨vv, hvv⟩ := view_of_isSome hdv
  have hlbr := Walk.LiftGo.range_half hls.img hvv
  have hv32 := MkApp.kid_facts2 hls.img hdv
  have hty0 := (MkApp.kid_facts2 hiok hkt).2.2
  obtain ⟨-, hu3, -, hlen8, -, hv32', -⟩ := il_let_units hiok hls.grow hv hbx
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : 48 ≤ dd := by lia
  have h12' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat =
      s.regs.rdi.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  have hj3 : s.regs.rbx.toBitVec.toNat + 3 < ls.img.us.length := by lia
  have hrdi : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = v :=
    unit_val hu3 hv32'
  have hjv : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat <
      ls.img.us.length := by rw [hrdi]; lia
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD
      (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat
      0#32 >>> 16)))).toNat = ls.st.lbr v := by
    rw [hrdi, rng64u]; exact hlbr
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letR_room _ h48 hd64]
  as_aux_lemma =>
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := ls.img.us) (by xent) hwB (fun hU => ?_)
    obtain ⟨rk, ak⟩ := hU.unit s.regs.rbx.toBitVec 12 3 rfl hj3
    obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)) hjv
    xrun hk
    ·
      have hle : ls.st.lbr v ≤ cOf t := by
        have h := ‹s.regs.rbp.toBitVec.ult _ = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
        rw [hlbrv, hbp] at h
        exact h
      have hcT : lbrCut ls.st v (cOf t) = true := by rw [LiftGo.cut_iff hcc]; exact decide_eq_true hle
      xcut (.letV ty v b s.regs.rdi.toBitVec.toNat ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hh32, hcc, hhd, hcut, hacc, hwA,
          hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, hv, hr1, h12', ?_, ?_,
          Ext.refl _, hdt', hls⟩
        · rw [hrdi]; exact ilwE_cut hcT
        · rw [hrdi]; exact hv32.2.2
      · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letR_room _ h48 hd64]
        xsep hm
    ·
      have hlt : cOf t < ls.st.lbr v := by
        have h := ‹s.regs.rbp.toBitVec.ult _ = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hlbrv, hbp] at h
        exact h
      have hcF : lbrCut ls.st v (cOf t) = false := by
        rw [LiftGo.cut_iff hcc]; exact decide_eq_false (Nat.not_le.mpr hlt)
      refine wpS_callD ?htgt (cal.go h48) (x := (GoArgs.sub x ls)) (F := ?Fc) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case htgt => xtgt
      case Fc =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [instLiftGoC, GoArgs.sub, StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [instLiftGoC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [hrdi]; exact hv32.2.2, by rw [hrdi]; exact hdv,
          by rw [hbp]; exact Or.inl hcc, by rw [hrdi, hbp]; exact hcF, htop,
          fun cc hcm => isSome_ext hls.ext (hcs cc hcm), hls.len, hnw, hls.memo', hls.stamps, hlim, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [instLiftGoC, GoArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, ⟨hwA.1, hwA.2⟩, hracc⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letR_stk hstk (by lia) hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (il_go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by letR_af)))
      case hway =>
        intro m' ra' st hw
        exact Runs.done (Or.inl (Or.inr (LiftOwn.up (ls := ls) hw hls h48 hd64 h14 h15 hkept hsp hrdi hbp (frame_down ht)
          (fun _ hx2 hw2 e => back_let2 hv hiok.wf hvs0 hr1 hx2 hw2 hcF e))))
      case hret =>
        intro s' _
        refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' => ig_wpS_openE fun gen' =>
          ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
        simp only [GoArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc'
        simp only [GoArgs.sub] at hlive' hmemo' hgr' hst'
        rw [hrdi, hbp] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls (hls.vsOK hvs0) hdv hrun hok' hvok' hvacc' hgr' hlen'
          hmemo' hst' hlive'
        have hr32 := (MkApp.kid_facts2 hok' hdr).2.2
        simp only [GoArgs.sub, ILCells, ILRange, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.letV ty v b s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', gen', ws'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hh32, hcc, hhd, hcut, hacc, hwA,
            hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hbx, hbp⟩, hv, hr1, h12', ?_, ?_, hX,
            isSome_ext hX hdt', hOK⟩
          · rw [ilwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letR_room _ h48 hd64]
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_lett {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) (V : Tables2) (mk dd : Nat) (x : GoArgs V) (pl : BitVec 64)
    (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd) (ty v b : Nat) :
    (cuts V mk dd x pl R ra t).Region (OutW V mk dd x R ra t) (.lett ty v b) := by
  xenter hk
  obtain ⟨hF, hdi, hsi, hbx, hbp, h12, hv⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩ := id hF
  obtain ⟨-, hvok, -, -, -, -, -, -, hwl, -, hmo, hsl, -, -⟩ := id hargs
  obtain ⟨-, hvacc, -, -⟩ := id hacc0
  have hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hiok hvok hvacc hwl hmo hsl
  have h48 : 48 ≤ dd := by lia
  have hwf := hiok.wf
  have hvs0 : VsOK x.st x.vs := il_vsOK hcs
  obtain ⟨hkt, hkv, -⟩ := kids_letE hwf hv
  obtain ⟨vt, hvt⟩ := view_of_isSome hkt
  have hlbr := Walk.LiftGo.range_half hiok hvt
  have ht32 := MkApp.kid_facts2 hiok hkt
  have hv32 := (MkApp.kid_facts2 hiok hkv).2.2
  have hrdi0 : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  obtain ⟨hu2, -, -, hj8, ht32', -, -⟩ := il_let_units hiok (Grow2.refl _) hv hrdi0
  have hj2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by lia
  have hrdi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = ty :=
    unit_val hu2 ht32'
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD
      (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat
      0#32 >>> 16)))).toNat = x.st.lbr ty := by
    rw [hrdi, rng64u]; exact hlbr
  have hrsi : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
  have htl : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat <
      x.img.us.length := by rw [hrdi]; lia
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := il_stack_top hstk (n := 40) (by lia)
  have e40 : t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec - 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e40] at hrs hws
  simp only [Mem2, Pushed2, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
  rw [ht, letR_split _ h48 hd64, ← h14, ← h15]
  xnormt
  as_aux_lemma =>
    xstep 6
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hwB (fun hU => ?_)
    obtain ⟨rk, ak⟩ := hU.unit s.regs.rdi.toBitVec 8 2 rfl (by lia)
    obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)) htl
    xrun hk
    ·
      have hle : x.st.lbr ty ≤ cOf t := by
        have h := ‹s.regs.rsi.toBitVec.ult _ = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
        rw [hlbrv, hrsi] at h
        exact h
      have hcT : lbrCut x.st ty (cOf t) = true := by rw [LiftGo.cut_iff hcc]; exact decide_eq_true hle
      xcut (.letT ty v b (LS.ofArgs x))
      · refine ⟨⟨⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h13, h14, h15, hdf, hkept, hal,
          hlim1, hdd, hlim, hh32, hcc, hhd, hcut, hacc, hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs,
          hacc0⟩, hrdi0, hrsi⟩, hv, ?_, ?_, hE⟩
        · rw [hrdi]; exact ilwE_cut hcT
        · rw [hrdi]; exact ht32.2.2
      · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
        rw [← hbx, ← hbp, ← h12, ← h14, ← h15, ht]
        xnormt
        xsep hm
    ·
      have hlt : cOf t < x.st.lbr ty := by
        have h := ‹s.regs.rsi.toBitVec.ult _ = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hlbrv, hrsi] at h
        exact h
      have hcF : lbrCut x.st ty (cOf t) = false := by
        rw [LiftGo.cut_iff hcc]; exact decide_eq_false (Nat.not_le.mpr hlt)
      rw [letR_join _ h48 hd64]
      refine wpS_callD ?htgt (cal.go h48) (x := (GoArgs.sub x (LS.ofArgs x))) (F := ?Fc) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case htgt => xtgt
      case Fc =>
        exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf x t) ∗ (s.regs.rsp.toBitVec ↦₆₄ pl) ∗ R
      case hd => lia
      case hmem =>
        simp only [instLiftGoC, GoArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
        xnormt
        xent
      case hal => rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [instLiftGoC, GoArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hiok, hE.vok, by rw [hrdi]; exact ht32.2.2, by rw [hrdi]; exact hkt,
          by rw [hrsi]; exact Or.inl hcc, by rw [hrdi, hrsi]; exact hcF, htop, hcs, hE.len, hnw, hE.memo', hE.stamps,
          hlim, ?_⟩
        intro hl
        have : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        lia
      case hacc =>
        simp only [instLiftGoC, GoArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc, hE.vacc, ⟨hwA.1, hwA.2⟩, hracc⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 24#64 - 8)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 - 24#64 - 8 =
          t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letR_stk hstk (by lia) hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (il_go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by letR_af)))
      case hway =>
        intro m' ra' st hw
        exact Runs.done (Or.inl (Or.inr (LiftOwn.up (ls := LS.ofArgs x) hw hE h48 hd64 h14 h15 hkept (by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp]; bv_omega) hrdi hrsi (frame_mid ht)
          (fun _ hx2 _ e => back_let1 hv hiok.wf hx2 hcF e))))
      case hret =>
        intro s' _
        refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' => ig_wpS_openE fun gen' =>
          ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
        simp only [GoArgs.sub, LS.ofArgs, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc'
        simp only [GoArgs.sub, LS.ofArgs] at hlive' hmemo' hgr' hst'
        rw [hrdi, hrsi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hE hvs0 hkt hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
        have hr32 := (MkApp.kid_facts2 hok' hdr).2.2
        simp only [GoArgs.sub, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64,
          Reg64s.set64]
        xrun hk
        xcut (.letT ty v b ⟨st', img', vi', gen', ws'⟩)
        · refine ⟨⟨⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h13, h14, h15, rfl, hkept, hal,
            hlim1, hdd, hlim, hh32, hcc, hhd, hcut, hacc, hwA, hnw, hstk, hiok, hd64, htop, hcs, hracc, hargs,
            hacc0⟩, hrdi0, hrsi⟩, hv, ?_, ?_, hOK⟩
          · rw [ilwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
          rw [← hbx, ← hbp, ← h12, ← h14, ← h15, ht]
          xnormt
          rw [letR_join _ h48 hd64]
          xsep hm

end ConLecheX86.F2.Prove.F5.InstLift.Go
