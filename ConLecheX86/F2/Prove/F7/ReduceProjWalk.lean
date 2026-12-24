import ConLecheX86.F2.Prove.F7.ReduceProj
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F5.Spine2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.ReduceProj
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## Two store facts the head's tests need -/

/-- A level list of the store has at most as many levels as the arena has words: its length is a machine
number (the test `cmpq %r8, %rsi` compares it as a 64-bit word). -/
theorem ls_len_lt {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat} {l : List Handle}
    (hls : st.viewLs? us = some l) : l.length < 2 ^ 64 := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewLs hls)
  have h1 : us + (2 + (l.length + 1) / 2) ≤ st.top := by
    have h := (hok.wf.span us ent hent).2
    rw [hev] at h
    exact h
  have h3 := hok.wf.top_le
  have h4 := hok.wf.cap_le
  lia

/-! ## The halves of a word, as the field function of the view -/

theorem fld_lt (w : BitVec 64) (lo n : Nat) : fld w lo n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)

theorem setWidth32_toNat (w : BitVec 64) : (BitVec.setWidth 32 w).toNat = fld w 0 32 := by
  simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth]
  lia

theorem ext32_toNat (w : BitVec 64) (s : Nat) : (BitVec.extractLsb' s 32 w).toNat = fld w s 32 := by
  show (BitVec.ofNat 32 (w.toNat >>> s)).toNat = fld w s 32
  simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

theorem setWidth64_toNat (w : BitVec 32) : (BitVec.setWidth 64 w).toNat = w.toNat := by
  have := w.isLt
  simp only [BitVec.toNat_setWidth]
  lia

/-- **The two words of the projection table**, split out of the environment's cells: word `p` as its two 32-bit
halves (at `rbx` and `rbx + 4`) and word `p + 1` (at `rbx + 8`), with the read right on all sixteen bytes. -/
theorem tbl_cells [XHost] {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} {rbx : BitVec 64} {p : Nat}
    (S : BitVec 64) (hr : EnvRep st fe img e) (ha : EnvAcc e) (hp2 : p + 2 ≤ e.ews.length)
    (hbx : rbx = e.eb + BitVec.ofNat 64 (8 * p)) :
    ∃ Rest : SepProp,
      EnvCells S e = (rbx ↦₃₂ (e.ews.getD p 0).extractLsb' 0 32) ∗
        (((rbx + 4#64) ↦₃₂ (e.ews.getD p 0).extractLsb' 32 32) ∗
          (((rbx + 8#64) ↦₆₄ e.ews.getD (p + 1) 0) ∗ Rest)) ∧
      RdOK rbx 16 := by
  have hel := hr.et_le
  have hg := hr.eb_geom
  have h1 : 0 < (e.ews.drop (p + 1)).length := by simp only [List.length_drop]; lia
  have hsub : (rbx - e.eb).toNat = 8 * p := by
    rw [show rbx - e.eb = BitVec.ofNat 64 (8 * p) by rw [hbx]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]; lia
  refine ⟨(((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)) ∗
    ((e.eb ↦₆₄* e.ews.take p) ∗
      ((rbx + 8#64 + BitVec.ofNat 64 (8 * 0) + 8#64) ↦₆₄* (e.ews.drop (p + 1)).drop 1)) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), ?_, RdOK.within_wr ha.1 (by lia)⟩
  have g0 : (e.ews.drop (p + 1)).getD 0 0#64 = e.ews.getD (p + 1) 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have e0 : rbx + 8#64 + BitVec.ofNat 64 (8 * 0) = rbx + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [EnvCells, words_cell e.eb e.ews p (by lia), ← hbx,
    words_cell (rbx + 8#64) (e.ews.drop (p + 1)) 0 h1, g0, e0, X86WP.Heap.pointsTo64_halves, sepConj_assoc]
  ac_rfl

/-! ## The walk's body -/

section Region

variable (W : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
/-- **The walk's body** at an application `cur = app f a`: on to `f`, with `a` in front of the accumulator; back
to the body when `f` is an application, else on to the head. -/
theorem r_walk {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ1 : RState) (φ1 : Nat)
    (e' : Handle) (cur : Nat) (acc : List Handle) :
    (cuts W K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.rpC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t)
      (.walk x1 σ1 φ1 e' cur acc) := by
  xenter hk
  obtain ⟨⟨hmid, hdx, hax, hfn, hargs, hlc, hbd⟩, f, a, hv⟩ := hpre
  have hmid0 := hmid
  obtain ⟨hsp, hdf, hkept, hbp, h14', h15', h14, h15, hal, hlim, hφn, hφt, hlo, hacc, harea, hrep, hgeo, hext, hφ1, hext_pk,
    hp, hle', hbx, h12, h13, vn, hvn⟩ := hmid
  have hok := hrep.1
  have hwf := hok.wf
  have hcur32 := hlc.lt32 hwf
  have he'32 := hle'.lt32 hwf
  have he'N : @LT.lt Nat _ e' (2 ^ 32) := he'32
  have hacc1 := hacc.of_geom hgeo
  have hRd : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
    rw [h15]; exact hacc1.1.2.1
  obtain ⟨-, hfl, -, hspan, -⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hdx' : s.regs.r9.toBitVec.toNat + 3 ≤ x1.img.us.length := by lia
  have hpk : x1.img.us.getD (cur + 1) 0 = BitVec.ofNat 32 f ∧ x1.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 a := hfl
  obtain ⟨hf, -, hlf, -⟩ := app_kids2 hwf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨-, -, -, hf3, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
  have hfv : (BitVec.setWidth 64 (x1.img.us.getD (s.regs.r9.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hdx]; exact unit_val hpk.1 (Nat.lt_trans hf hcur32)
  have hfv' : (x1.img.us.getD (s.regs.r9.toBitVec.toNat + 1) 0#32).toNat = f := by
    rw [hdx]; exact unit_nat hpk.1 (Nat.lt_trans hf hcur32)
  have hfb : (BitVec.setWidth 64 (x1.img.us.getD (s.regs.r9.toBitVec.toNat + 1) 0#32)).toNat + 3 ≤
      x1.img.us.length := by
    rw [hfv]; exact hf3
  simp only [BodyMem, KCells, StoreCells2]
  rw [← h15]
  have hretS : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hsp]; exact StackOK.ret (t := t) (harea.guard (slack := 0) (by have := harea.1; lia)) (by decide)
  xrun hk
  ·
    have h5 := ‹BitVec.setWidth 8 (x1.img.us.getD _ 0#32) = 5#8›
    rw [hfv] at h5
    have ht5 := tag8_is hok.arena hvf (by decide) h5
    obtain ⟨f', a', rfl⟩ := (ConLecheX86.Prove.F5.Spine.tag_app_iff vf).mp ht5
    xcut (.walk x1 σ1 φ1 e' f (a :: acc))
    · refine ⟨⟨hmid0, ?_, ?_, ?_, ?_, hlf, ?_⟩, f', a', hvf⟩
      · show (BitVec.setWidth 64 (x1.img.us.getD (s.regs.r9.toBitVec.toNat + 1) 0#32)).toNat = f
        exact hfv
      · show (s.regs.r10.toBitVec + 1#64).toNat = (a :: acc).length
        rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
        simp only [List.length_cons]
        lia
      · rw [hfn, ConLecheX86.Prove.F5.Spine.appFnS_app hv hf]
      · rw [hargs, ConLecheX86.Prove.F5.Spine.appArgsAccS_app hv hf]
      · simp only [List.length_cons]
        lia
    · simp only [BodyMem, KCells, StoreCells2]
      rw [← h15]
      xsep hm
    all_goals lia
  ·
    have h5f := ‹(BitVec.setWidth 8 (x1.img.us.getD _ 0#32) == 5#8) = false›
    rw [hfv] at h5f
    have ht5 := tag8_not hok.arena hvf (by decide) h5f
    xcut (.head x1 σ1 φ1 e' f (a :: acc))
    · refine ⟨⟨hmid0, ?_, ?_, ?_, ?_, hlf, ?_⟩, ?_⟩
      · show (BitVec.setWidth 64 (x1.img.us.getD (s.regs.r9.toBitVec.toNat + 1) 0#32)).toNat = f
        exact hfv
      · show (s.regs.r10.toBitVec + 1#64).toNat = (a :: acc).length
        rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
        simp only [List.length_cons]
        lia
      · rw [hfn, ConLecheX86.Prove.F5.Spine.appFnS_app hv hf]
      · rw [hargs, ConLecheX86.Prove.F5.Spine.appArgsAccS_app hv hf]
      · simp only [List.length_cons]
        lia
      · intro f' a' he
        rw [hvf] at he
        cases he
        exact ht5 rfl
    · simp only [BodyMem, KCells, StoreCells2]
      rw [← h15]
      xsep hm
    all_goals lia

/-! ## The head's tests -/

set_option maxHeartbeats 8000000 in
/-- **The head's three tests** at the spine's constant head `cur`: `none` when one fails; when all hold, the take
(the field is the spine's last argument) or the step loop's body. -/
theorem r_hit {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : G W) (cur : Nat) (acc : List Handle) :
    (cuts W K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.rpC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t) (.hit g cur acc) := by
  xenter hk
  obtain ⟨hb, hr1, h13, hdx, hax, hfn, hargs, hlc, hbd, kk, us, hv⟩ := hpre
  have hb0 := hb
  obtain ⟨hsp, hdf, hkept, hbp, h14', h15', h14, h15, hal, hlim, hφn, hφt, hlo, hacc, harea, hrep, hgeo, hext, hφ1, hext_pk,
    hp, hle', hfp, hi, hw0, hw1, hw2, hp2⟩ := hb
  have hr10 := hr1
  obtain ⟨hbx, h12, h8⟩ := hr1
  have hok := hrep.1
  have hwf := hok.wf
  have hcur32 := hlc.lt32 hwf
  have he'32 := hle'.lt32 hwf
  have he'N : @LT.lt Nat _ g.e' (2 ^ 32) := he'32
  have hacc1 := hacc.of_geom hgeo
  have hRd : RdOK s.regs.r15.toBitVec (4 * g.x1.img.us.length) := by
    rw [h15]; exact hacc1.1.2.1
  have henv : EnvRep g.σ1.store x.fe g.x1.img g.x1.env := hrep.2.2.1.1
  have heacc : EnvAcc g.x1.env := hacc1.2.2.1
  have hp2' : g.p + 2 ≤ g.x1.env.ews.length := hp2
  have hbx' : s.regs.rdi.toBitVec = g.x1.env.eb + BitVec.ofNat 64 (8 * g.p) := hbx
  obtain ⟨Rest, hR, hRdb⟩ := tbl_cells (e := g.x1.env) (p := g.p)
    (rbx := s.regs.rdi.toBitVec) x.S henv heacc hp2' hbx'
  have hR2 : ∀ B : BitVec 64, (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S B g.x1.env =
      (s.regs.rdi.toBitVec ↦₃₂ (g.x1.env.ews.getD g.p 0).extractLsb' 0 32) ∗
        (((s.regs.rdi.toBitVec + 4#64) ↦₃₂ (g.x1.env.ews.getD g.p 0).extractLsb' 32 32) ∗
          (((s.regs.rdi.toBitVec + 8#64) ↦₆₄ g.x1.env.ews.getD (g.p + 1) 0) ∗ Rest)) := fun _ => hR
  have hsl : cStackSlack = 331776 := rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hsr := s.regs.rsp.toBitVec.isLt
  obtain ⟨htag, hfl, hone, hspan, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hdx' : s.regs.r9.toBitVec.toNat + 3 ≤ g.x1.img.us.length := by lia
  have hw0' : fld (g.x1.env.ews.getD g.p 0) 0 32 = g.tb.ctor := hw0
  have hw1' : fld (g.x1.env.ews.getD g.p 0) 32 32 = g.tb.numFields := hw1
  have hw2' : fld (g.x1.env.ews.getD (g.p + 1) 0) 0 32 = g.tb.numParams := hw2
  have hctl : g.tb.ctor < 2 ^ 32 := by rw [← hw0']; exact fld_lt _ _ _
  have hnfl : g.tb.numFields < 2 ^ 32 := by rw [← hw1']; exact fld_lt _ _ _
  have hnpl : g.tb.numParams < 2 ^ 32 := by rw [← hw2']; exact fld_lt _ _ _
  have hct : (BitVec.extractLsb' 0 32 (g.x1.env.ews.getD g.p 0#64)).toNat = g.tb.ctor := by
    rw [ext32_toNat]; exact hw0'
  have hnf : (BitVec.setWidth 64 (BitVec.extractLsb' 32 32 (g.x1.env.ews.getD g.p 0#64))).toNat =
      g.tb.numFields := by
    rw [setWidth64_toNat, ext32_toNat]; exact hw1'
  have hnp : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.x1.env.ews.getD (g.p + 1) 0#64))).toNat =
      g.tb.numParams := by
    rw [setWidth64_toNat, setWidth32_toNat]; exact hw2'
  have hsum : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.x1.env.ews.getD (g.p + 1) 0#64)) +
      BitVec.setWidth 64 (BitVec.extractLsb' 32 32 (g.x1.env.ews.getD g.p 0#64))).toNat =
      g.tb.numParams + g.tb.numFields := by
    rw [BitVec.toNat_add, hnp, hnf]
    lia
  simp only [BodyMem, KCells, StoreCells2, hR2]
  rw [← h15]
  have hretS : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hsp]; exact StackOK.ret (t := t) (harea.guard (slack := 0) (by have := harea.1; lia)) (by decide)
  xrun hk
  ·
    obtain ⟨l, hls, hcount, hus4, hus32, hkk32, vn, hvn⟩ := const_ls hok hv
    have hpkc : u64At g.x1.img.us (cur + 2) = pack kk us := hfl
    obtain ⟨hu2, hu3⟩ := u64At_pack hpkc hkk32 hus32
    have hu3' : g.x1.img.us.getD (cur + 3) 0 = BitVec.ofNat 32 us := hu3
    obtain ⟨-, -, -, hsp8, -⟩ := ConLecheX86.Prove.Store.live_facts2 hok hv
    have h8u : (Node.e (NodeE.const kk us)).units = 8 := by
      first | rfl | simp [Node.units, Node.small, Node.words]
    rw [h8u] at hsp8
    have hdx4 : s.regs.r9.toBitVec.toNat + 4 ≤ g.x1.img.us.length := by lia
    have hsiv : (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.r9.toBitVec.toNat + 3) 0#32)).toNat = us := by
      rw [hdx]; exact unit_val hu3' hus32
    have hsi4 : (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.r9.toBitVec.toNat + 3) 0#32)).toNat + 4 ≤
        g.x1.img.us.length := by
      rw [hsiv]; lia
    have hcount' : u64At g.x1.img.us (us + 2) = BitVec.ofNat 64 l.length := hcount
    have hna : ∀ f a, (NodeE.const kk us) ≠ .app f a := by rintro f a h; exact NodeE.noConfusion h
    have hfnh : Red.appFnS g.σ1.store g.e' = some cur := by
      rw [hfn, ConLecheX86.Prove.F5.Spine.appFnS_other hv hna]
    have hargsh : Red.appArgsAccS g.σ1.store g.e' [] = some acc := by
      rw [hargs, ConLecheX86.Prove.F5.Spine.appArgsAccS_other hv hna]
    have hlsh : g.σ1.store.lsLen? us = some l.length := by
      simp only [Store.lsLen?, hls, Option.map_some]
    have hlls := ls_len_lt hok hls
    have h8lt : g.tb.levelParams.length < 2 ^ 64 := by
      rw [← h8]; exact s.regs.r8.toBitVec.isLt
    have hlokk : (g.x1.img.us.getD (s.regs.r9.toBitVec.toNat + 2) 0#32).toNat = kk := by
      rw [hdx]; exact unit_nat hu2 hkk32
    have hceq : g.x1.img.us.getD (s.regs.r9.toBitVec.toNat + 2) 0#32 = BitVec.extractLsb' 0 32 (g.x1.env.ews.getD g.p 0#64) := by
      first
      | assumption
      | (have h : BitVec.setWidth 32 (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.r9.toBitVec.toNat + 2) 0#32)) = BitVec.extractLsb' 0 32 (g.x1.env.ews.getD g.p 0#64) := by
           assumption
         simpa using h)
    have hqe : s.regs.r10.toBitVec =
        BitVec.setWidth 64 (BitVec.setWidth 32 (g.x1.env.ews.getD (g.p + 1) 0#64)) +
          BitVec.setWidth 64 (BitVec.extractLsb' 32 32 (g.x1.env.ews.getD g.p 0#64)) := by assumption
    have hkkeq : kk = g.tb.ctor := by
      have h := congrArg BitVec.toNat hceq
      rw [hlokk, hct] at h
      exact h
    have hlen : acc.length = g.tb.numParams + g.tb.numFields := by
      have h := congrArg BitVec.toNat hqe
      rw [hax, hsum] at h
      exact h
    have hrsiN : (BitVec.setWidth 64 (BitVec.extractLsb' 32 32 (g.x1.env.ews.getD g.p 0#64)) -
        s.regs.rsi.toBitVec - 1#64).toNat = g.tb.numFields - x.a.i - 1 := by
      rw [BitVec.toNat_sub, BitVec.toNat_sub, hnf, h12]
      simp only [BitVec.toNat_ofNat]
      lia
    xstep
    ·
      rename_i hlevf0
      have hlevf : (u64At g.x1.img.us ((BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.r9.toBitVec.toNat + 3) 0#32)).toNat + 2) ==
          s.regs.r8.toBitVec) = false := hlevf0
      rw [hsiv, hcount'] at hlevf
      clear hlevf0
      xrun hk
      simp only [beq_eq_false_iff_ne, ne_eq] at hlevf
      have hlne : l.length ≠ g.tb.levelParams.length := by
        intro he
        exact hlevf (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, h8, he]; lia))
      xend
      refine ret_out W K none g.σ1 g.x1 g.φ1 hsp rfl hdf hbp hkept
        ⟨run_condfalse hp hfp hfnh hv hargsh hlsh (by rintro ⟨-, -, -, he⟩; exact hlne he), rfl,
          hrep, hgeo, hext, hφ1, hext_pk⟩ hm ?_
      simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, hR2]
      rw [← h14, ← h15]
      xent
    ·
      rename_i hlev0 _ hz
      have hlev : u64At g.x1.img.us ((BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.r9.toBitVec.toNat + 3) 0#32)).toNat + 2) =
          s.regs.r8.toBitVec := hlev0
      rw [hsiv, hcount'] at hlev
      clear hlev0
      have hleq : l.length = g.tb.levelParams.length := by
        have h := congrArg BitVec.toNat hlev
        rw [BitVec.toNat_ofNat, h8] at h
        lia
      have hacclt : acc.length < 2 ^ 32 := by lia
      have hz0 : g.tb.numFields - x.a.i - 1 = 0 := by
        have h := congrArg BitVec.toNat (‹BitVec.setWidth 64 (BitVec.extractLsb' 32 32 (g.x1.env.ews.getD g.p 0#64)) -
          s.regs.rsi.toBitVec - 1#64 = 0#64›)
        rw [hrsiN] at h
        simp only [BitVec.toNat_ofNat] at h
        lia
      have hidx : g.tb.numParams + x.a.i + 1 = acc.length := by lia
      xcut (.take g cur kk us l.length acc g.e')
      · refine ⟨hb0, hr10, ⟨hfnh, hv, hargsh, hlsh, hkkeq, hlen, hleq, hacclt, hkk32⟩, hax,
          ?_, ?_, ?_, Nat.le_of_eq hidx⟩
        · show (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.r9.toBitVec.toNat + 2) 0#32)).toNat = kk
          rw [hdx]
          exact unit_val hu2 hkk32
        · exact h13
        · rw [hidx, List.take_length]
          exact hargsh
      · simp only [BodyMem, KCells, StoreCells2, hR2]
        rw [← h15]
        xsep hm
      all_goals lia
    ·
      rename_i hlev0 _ hnz
      have hlev : u64At g.x1.img.us ((BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.r9.toBitVec.toNat + 3) 0#32)).toNat + 2) =
          s.regs.r8.toBitVec := hlev0
      rw [hsiv, hcount'] at hlev
      clear hlev0
      have hnz1 : 1 ≤ g.tb.numFields - x.a.i - 1 := by
        have h := ‹(BitVec.setWidth 64 (BitVec.extractLsb' 32 32 (g.x1.env.ews.getD g.p 0#64)) -
          s.regs.rsi.toBitVec - 1#64 == 0#64) = false›
        simp only [beq_eq_false_iff_ne, ne_eq] at h
        have h' : (BitVec.setWidth 64 (BitVec.extractLsb' 32 32 (g.x1.env.ews.getD g.p 0#64)) -
            s.regs.rsi.toBitVec - 1#64).toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
        rw [hrsiN] at h'
        lia
      xrun hk
      have hleq : l.length = g.tb.levelParams.length := by
        have h := congrArg BitVec.toNat hlev
        rw [BitVec.toNat_ofNat, h8] at h
        lia
      have hacclt : acc.length < 2 ^ 32 := by lia
      have hidx : g.tb.numParams + x.a.i + 1 + (g.tb.numFields - x.a.i - 1) = acc.length := by lia
      xcut (.step g cur kk us l.length acc g.e' (g.tb.numFields - x.a.i - 1))
      · refine ⟨hb0, hr10, ⟨hfnh, hv, hargsh, hlsh, hkkeq, hlen, hleq, hacclt, hkk32⟩, hax,
          ?_, ?_, ?_, ?_, Nat.le_of_eq hidx, hnz1⟩
        · show (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.r9.toBitVec.toNat + 2) 0#32)).toNat = kk
          rw [hdx]
          exact unit_val hu2 hkk32
        · exact h13
        · show (BitVec.setWidth 64 (BitVec.extractLsb' 32 32 (g.x1.env.ews.getD g.p 0#64)) -
            s.regs.rsi.toBitVec - 1#64).toNat = g.tb.numFields - x.a.i - 1
          exact hrsiN
        · rw [hidx, List.take_length]
          exact hargsh
      · simp only [BodyMem, KCells, StoreCells2, hR2]
        rw [← h15]
        xsep hm
      all_goals lia
  ·
    have hcf : g.x1.img.us.getD (s.regs.r9.toBitVec.toNat + 2) 0#32 ≠ BitVec.extractLsb' 0 32 (g.x1.env.ews.getD g.p 0#64) := by
      first
      | (have h : (g.x1.img.us.getD (s.regs.r9.toBitVec.toNat + 2) 0#32 == BitVec.extractLsb' 0 32 (g.x1.env.ews.getD g.p 0#64)) = false := by assumption
         simpa using h)
      | (have h : (BitVec.setWidth 32 (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.r9.toBitVec.toNat + 2) 0#32)) == BitVec.extractLsb' 0 32 (g.x1.env.ews.getD g.p 0#64)) = false := by
           assumption
         simpa using h)
    obtain ⟨l, hls, hcount, hus2, hus32, hkk32, vn, hvn⟩ := const_ls hok hv
    have hpkc : u64At g.x1.img.us (cur + 2) = pack kk us := hfl
    obtain ⟨hu2, -⟩ := u64At_pack hpkc hkk32 hus32
    have hna : ∀ f a, (NodeE.const kk us) ≠ .app f a := by rintro f a h; exact NodeE.noConfusion h
    have hfnh : Red.appFnS g.σ1.store g.e' = some cur := by
      rw [hfn, ConLecheX86.Prove.F5.Spine.appFnS_other hv hna]
    have hargsh : Red.appArgsAccS g.σ1.store g.e' [] = some acc := by
      rw [hargs, ConLecheX86.Prove.F5.Spine.appArgsAccS_other hv hna]
    have hlsh : g.σ1.store.lsLen? us = some l.length := by
      simp only [Store.lsLen?, hls, Option.map_some]
    have hlokk : (g.x1.img.us.getD (s.regs.r9.toBitVec.toNat + 2) 0#32).toNat = kk := by
      rw [hdx]; exact unit_nat hu2 hkk32
    have hkkne : kk ≠ g.tb.ctor := fun he =>
      hcf (BitVec.eq_of_toNat_eq (by rw [hlokk, hct, he]))
    xend
    refine ret_out W K none g.σ1 g.x1 g.φ1 hsp rfl hdf hbp hkept
      ⟨run_condfalse hp hfp hfnh hv hargsh hlsh (by rintro ⟨he, -, -, -⟩; exact hkkne he), rfl,
        hrep, hgeo, hext, hφ1, hext_pk⟩ hm ?_
    simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, hR2]
    rw [← h14, ← h15]
    xent
  ·
    have hqf : (s.regs.r10.toBitVec ==
        BitVec.setWidth 64 (BitVec.setWidth 32 (g.x1.env.ews.getD (g.p + 1) 0#64)) +
          BitVec.setWidth 64 (BitVec.extractLsb' 32 32 (g.x1.env.ews.getD g.p 0#64))) = false := by
      assumption
    obtain ⟨l, hls, hcount, hus2, hus32, hkk32, vn, hvn⟩ := const_ls hok hv
    have hna : ∀ f a, (NodeE.const kk us) ≠ .app f a := by rintro f a h; exact NodeE.noConfusion h
    have hfnh : Red.appFnS g.σ1.store g.e' = some cur := by
      rw [hfn, ConLecheX86.Prove.F5.Spine.appFnS_other hv hna]
    have hargsh : Red.appArgsAccS g.σ1.store g.e' [] = some acc := by
      rw [hargs, ConLecheX86.Prove.F5.Spine.appArgsAccS_other hv hna]
    have hlsh : g.σ1.store.lsLen? us = some l.length := by
      simp only [Store.lsLen?, hls, Option.map_some]
    simp only [beq_eq_false_iff_ne, ne_eq] at hqf
    have hlenne : acc.length ≠ g.tb.numParams + g.tb.numFields := fun he =>
      hqf (BitVec.eq_of_toNat_eq (by rw [hax, hsum, he]))
    xend
    refine ret_out W K none g.σ1 g.x1 g.φ1 hsp rfl hdf hbp hkept
      ⟨run_condfalse hp hfp hfnh hv hargsh hlsh (by rintro ⟨-, -, he, -⟩; exact hlenne he), rfl,
        hrep, hgeo, hext, hφ1, hext_pk⟩ hm ?_
    simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, hR2]
    rw [← h14, ← h15]
    xent

end Region

end ConLecheX86.F2.Prove.F7.ReduceProj
