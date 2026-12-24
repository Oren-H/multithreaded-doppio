import ConLecheX86.F2.Prove.F7.IotaRecBase
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Prove.F7.IotaRecD

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (hs BufCells BufAcc BufOK IsName)

namespace ConLecheX86.F2.Prove.F7.IotaRecD
open_if_ns ConLecheX86.Prove.F7.IotaRecD
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open ConLecheX86.F2.Prove.F7.IotaRec
open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The model's values of region D -/

/-- **The model's rest at CD**: the body, then the range walk over the values. -/
theorem restD_run {fe : EnvV} {c us cj : Handle} {mI rP cnP : Nat} {vs ms : List (BitVec 32)}
    {σ σ₁ σ₂ : RState} {body r : Handle}
    (hb : ruleBodyAtH fe (ruleBodyComputeF2 fe) (c, cj, us) σ = .ok (body, σ₁))
    (hr : Red.instRevRangeF2 body ((vs.take (min rP (mI + 1)) ++ ms.drop cnP).map BitVec.toNat).toArray 0
      (vs.take (min rP (mI + 1)) ++ ms.drop cnP).length 0 σ₁ = .ok (r, σ₂)) :
    ConLecheX86.F2.Prove.F7.IotaRec.restD fe c us mI rP (hs vs).toArray cj (hs ms).toArray cnP σ = .ok (some r, σ₂) := by
  unfold ConLecheX86.F2.Prove.F7.IotaRec.restD
  rw [RM.bind_ok hb, ConLecheX86.Prove.F7.IotaRecD.iotaValsH_cells]
  have hsz : ((vs.take (min rP (mI + 1)) ++ ms.drop cnP).map BitVec.toNat).toArray.size =
      (vs.take (min rP (mI + 1)) ++ ms.drop cnP).length := by simp
  show (Red.instRevRangeF2 body _ 0 _ 0 >>= fun r => pure (some r)) σ₁ = _
  rw [hsz, RM.bind_ok hr]
  rfl

/-! ## Regions of the stack -/

section Mem

/-- A buffer of u32 cells with its padding is the `rnd16` bytes at its address. -/
theorem buf_region (a : BitVec 64) (cs : List (BitVec 32)) (h : a.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length ≤ 2 ^ 64) :
    (ConLecheX86.Prove.Store.pointsToWords32 a cs ∗
      memRegion (a + BitVec.ofNat 64 (4 * cs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length)) ⊢
      memRegion a (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length) := by
  have h4 : 4 * cs.length ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; lia
  rw [show ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length = 4 * cs.length + (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length) by lia,
    ConLecheX86.Prove.F7.IotaRecD.region_cat (c := a + BitVec.ofNat 64 (4 * cs.length)) rfl (by lia)]
  rw [show 4 * cs.length + (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length) - 4 * cs.length = ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length by
    lia]
  exact sepConj_mono_left (ConLecheX86.Prove.F7.IotaRecD.words32_region a cs (by lia))

theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := ConLecheX86.Prove.F7.IotaRecD.bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

/-- `4 k` bytes are `k` u32 cells. -/
theorem region_words32 (a : BitVec 64) (k : Nat) (h : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) ⊢ ∃∗ cs : List (BitVec 32), ⌜cs.length = k⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a cs := by
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    exact Entails.sepExists_right [] (SepProp.pure_intro rfl)
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 + 4 * k by lia, memRegion_split a 4 (4 * k) (by lia), memRegion_four]
    intro hh hp
    obtain ⟨h1, h2, hd, hu, ⟨v, hv⟩, hr⟩ := hp
    obtain ⟨cs, hcs⟩ := ih (a + BitVec.ofNat 64 4) (by lia) h2 hr
    dsimp only at hcs hv
    rw [pure_sepConj] at hcs
    refine ⟨v :: cs, ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨by simp [hcs.1], ?_⟩
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons]
    exact ⟨h1, h2, hd, hu, hv, hcs.2⟩

/-- Opening the cells of a fresh stack buffer at an exit: `4 k` bytes at `a` become `k` cells `cur`. -/
theorem ex_cells {P Rest : SepProp} {a : BitVec 64} {k : Nat} {Q : List (BitVec 32) → SepProp}
    (h4 : 4 * k ≤ 2 ^ 64) (hs : P ⊢ memRegion a (4 * k) ∗ Rest)
    (hq : ∀ cur : List (BitVec 32), cur.length = k →
      (ConLecheX86.Prove.Store.pointsToWords32 a cur ∗ Rest) ⊢ Q cur) :
    P ⊢ ∃∗ cur, ⌜cur.length = k⌝ ∗ Q cur := by
  intro h hP
  obtain ⟨h1, h2, hd, hu, hr, hrest⟩ := hs h hP
  obtain ⟨cur, hc⟩ := region_words32 a k h4 h1 hr
  dsimp only at hc
  rw [pure_sepConj] at hc
  refine ⟨cur, ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨hc.1, hq cur hc.1 h ⟨h1, h2, hd, hu, hc.2, hrest⟩⟩

end Mem

/-- `anyHeap ∗ R` from a memory whose `∗`-spine ends in `R`. -/
macro "xanyR " h:term : tactic => `(tactic| first
  | exact any_frame $h
  | exact any_absorb (any_frame $h)
  | exact any_absorb (any_absorb (any_frame $h))
  | exact any_absorb (any_absorb (any_absorb (any_frame $h)))
  | exact any_absorb (any_absorb (any_absorb (any_absorb (any_frame $h))))
  | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_frame $h)))))
  | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_frame $h))))))
  | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_frame $h)))))))
  | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb
      (any_frame $h))))))))
  | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb
      (any_absorb (any_frame $h))))))))))

/-! ## Facts of the store and the environment that region D reads -/

section Facts

/-- A handle that decodes as a name holds a name node. -/
theorem isName_of_decodeN {st : Store} {n : Handle} (hd : (st.decodeN n).isSome) : IsName st n := by
  cases hv : st.viewN? n with
  | none =>
    rw [Store.decodeN.eq_def, hv] at hd
    simp at hd
  | some nv =>
    refine ⟨nv, ?_⟩
    unfold Store.viewN? at hv
    cases hn : st.node? n with
    | none => rw [hn] at hv; cases hv
    | some w =>
      rw [hn] at hv
      cases w with
      | n x => simp only [Option.some.injEq] at hv; rw [hv]
      | e x => cases hv
      | l x => cases hv
      | ls x => cases hv
      | s x => cases hv
      | bs x => cases hv

theorem const_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {H n us : Nat}
    (hv : st.viewE? H = some (.const n us)) :
    img.us.getD (H + 2) 0 = BitVec.ofNat 32 n ∧ H + 4 ≤ img.us.length ∧ H < 2 ^ 32 ∧ us < 2 ^ 32 ∧ n < 2 ^ 32 ∧
      IsName st n := by
  obtain ⟨ent, he, hn⟩ := viewE_entry hv
  have hfo := (hok.arena.node H ent he).2
  rw [hn] at hfo
  have hsp := (hok.wf.span H ent he).2
  rw [hn] at hsp
  have htop := hok.top
  have hle := hok.wf.top_le
  have hcap := hok.wf.cap_le
  have hlen := hok.arena.len
  have hb := (handle_bounds hok.wf (ConLecheX86.Link.node?_of_viewE hv)).2
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [Store.decodeE.eq_def, hv] at hE
  simp only at hE
  obtain ⟨nn, lus, hN, hL, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hE
  obtain ⟨hnH, hN'⟩ := ConLecheX86.Link.below_eq_some.mp hN
  obtain ⟨husH, -⟩ := ConLecheX86.Link.below_eq_some.mp hL
  simp only [Node.words, handle_eq] at hsp hnH husH
  exact ⟨(u64At_pack hfo (by lia) (by lia)).1, by lia, hb, by lia, by lia,
    isName_of_decodeN (by rw [hN']; rfl)⟩

/-- The recursor's environment area as one word list beside the rest of `EnvCells`. -/
theorem env_split (S : BitVec 64) {e : EnvImg} {base : BitVec 64} {ws : List (BitVec 64)} {lim : Nat}
    (h : ConLecheX86.Prove.F7.IotaRec.RecArea e base ws lim) : ∃ rest : SepProp, EnvCells S e = (base ↦₆₄* ws) ∗ rest := by
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · refine ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
        ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
        ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗
        ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗ ((S + 1392#64) ↦₆₄ e.rb) ∗
        ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗
        (e.rb ↦₆₄* e.rws), ?_⟩
    apply SepProp.Entails.antisymm <;> (simp only [EnvCells]; xent)
  · refine ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
        ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
        ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗
        ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗ ((S + 1392#64) ↦₆₄ e.rb) ∗
        ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗
        (e.mb ↦₆₄* e.mws), ?_⟩
    apply SepProp.Entails.antisymm <;> (simp only [EnvCells]; xent)

/-- The recursor's area: its word count inside the list, no wrap, readable. -/
theorem recArea_facts [XHost] {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} {base : BitVec 64}
    {ws : List (BitVec 64)} {lim : Nat} (hrep : EnvRep st fe img e) (hacc : EnvAcc e)
    (h : ConLecheX86.Prove.F7.IotaRec.RecArea e base ws lim) :
    lim ≤ ws.length ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK base (8 * ws.length) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨hrep.et_le, hrep.eb_geom.2, RdOK.of_wr hacc.1⟩
  · exact ⟨hrep.rt_le, (Nat.le_of_lt hrep.rb_geom.2), RdOK.of_wr hacc.2.2.2⟩

/-- A read inside a readable span, at a byte offset. -/
theorem rd_at [XHost] {base : BitVec 64} {N j n : Nat} (h : RdOK base N) (hj : j + n ≤ N) (hj64 : j < 2 ^ 64) :
    RdOK (base + BitVec.ofNat 64 j) n :=
  RdOK.within h (by
    rw [show base + BitVec.ofNat 64 j - base = BitVec.ofNat 64 j by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hj64]
    exact hj)

/-- The low half of a word, zero-extended (`movl`), as a number. -/
theorem zx_fld (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = ConLecheX86.Prove.Store.fld w 0 32 := by
  simp only [BitVec.toNat_setWidth, ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]
  have := w.isLt
  lia

theorem getD_set_ne2 {fr : List (BitVec 64)} {i j : Nat} {v : BitVec 64} (h : i ≠ j) :
    (fr.set j v).getD i 0#64 = fr.getD i 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h, ite_false]

/-- The buffer's bytes (`leaq (%r12,%r13); leaq 15(,%rcx,4); andq $-16`). -/
theorem rnd_mask (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 60) :
    ((a + b) * 4#64 + 15#64 &&& 18446744073709551600#64) = BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (a.toNat + b.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  rw [ConLecheX86.Prove.F7.IotaRecD.mask16]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, ConLecheX86.Prove.F7.IotaRec.rnd16]
  lia

end Facts

/-! ## The frame relative to `rbp` -/

section Frame

variable [XHost]

/-- The return cell and the four pushed words, relative to the frame base `b` (`rbp`; the entry's `rsp` is
`b + 248`). -/
def Push4 (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 248#64) ↦₆₄ ra.toBitVec) ∗ ((b + 240#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 232#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 224#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 216#64) ↦₆₄ t.regs.r13.toBitVec)

omit [XHost] in
theorem saved_eq {t : MachineData} {ra : Int64} {b : BitVec 64} (hb : b = fb t) : Saved t ra = Push4 ra t b := by
  have e0 : t.regs.rsp.toBitVec = b + 248#64 := by rw [hb, fb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = b + 240#64 := by rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = b + 232#64 := by rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = b + 224#64 := by rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : t.regs.rsp.toBitVec - 32#64 = b + 216#64 := by rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Saved, Push4, e1, e2, e3, e4]
  rw [e0]

omit [XHost] in
theorem fb_toNat {t : MachineData} (h : 248 ≤ t.regs.rsp.toBitVec.toNat) :
    (fb t).toNat + 248 = t.regs.rsp.toBitVec.toNat := by
  unfold fb; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; lia

omit [XHost] in
set_option maxRecDepth 20000 in
/-- **The frame closed at the return**: the area below `rsp`, the buffers up to `rbp` (`Bm`), the 27 frame words,
the four pushed words are the area up to the entry's `rsp`; the return cell a region. -/
theorem close_mem {lo rs b ra w1 w2 w3 w4 : BitVec 64} {fr : List (BitVec 64)} {Bm A B C R : SepProp}
    (hfr : fr.length = 27) (hBm : Bm ⊢ memRegion rs (b.toNat - rs.toNat))
    (h1 : lo.toNat ≤ rs.toNat) (h2 : rs.toNat ≤ b.toNat) (h3 : b.toNat + 256 ≤ 2 ^ 64) :
    (A ∗ B ∗ C ∗ memRegion lo (rs.toNat - lo.toNat) ∗ (Bm ∗ (b ↦₆₄* fr) ∗ (((b + 248#64) ↦₆₄ ra) ∗
      ((b + 240#64) ↦₆₄ w1) ∗ ((b + 232#64) ↦₆₄ w2) ∗ ((b + 224#64) ↦₆₄ w3) ∗ ((b + 216#64) ↦₆₄ w4)) ∗ R)) ⊢
    memRegion (b + 248#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 248#64).toNat - lo.toNat)) ∗ R) := by
  have hwr : (b ↦₆₄* fr) ⊢ memRegion b 216 := by
    have := ConLecheX86.Prove.F7.IotaRecD.words64_region b fr (by lia); rwa [hfr] at this
  have e248 : (b + 248#64).toNat = b.toNat + 248 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion lo ((b + 248#64).toNat - lo.toNat) =
      memRegion lo (rs.toNat - lo.toNat) ∗ (memRegion rs (b.toNat - rs.toNat) ∗ (memRegion b 216 ∗
        (memRegion (b + 216#64) 8 ∗ (memRegion (b + 224#64) 8 ∗ (memRegion (b + 232#64) 8 ∗
          memRegion (b + 240#64) 8))))) := by
    have := lo.isLt; have := rs.isLt
    rw [e248, show b.toNat + 248 - lo.toNat =
      (rs.toNat - lo.toNat) + ((b.toNat - rs.toNat) + (216 + (8 + (8 + (8 + 8))))) by lia]
    rw [ConLecheX86.Prove.F7.IotaRecD.region_cat (c := rs) (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
      (by lia)]
    rw [ConLecheX86.Prove.F7.IotaRecD.region_cat (c := b) (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
      (by lia)]
    rw [ConLecheX86.Prove.F7.IotaRecD.region_cat (c := b + 216#64) (by rfl) (by lia)]
    rw [ConLecheX86.Prove.F7.IotaRecD.region_cat (c := b + 224#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)]
    rw [ConLecheX86.Prove.F7.IotaRecD.region_cat (c := b + 232#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)]
    rw [ConLecheX86.Prove.F7.IotaRecD.region_cat (c := b + 240#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)]
  rw [hsplit]
  have hpush : (((b + 248#64) ↦₆₄ ra) ∗ ((b + 240#64) ↦₆₄ w1) ∗ ((b + 232#64) ↦₆₄ w2) ∗ ((b + 224#64) ↦₆₄ w3) ∗
      ((b + 216#64) ↦₆₄ w4)) ⊢ memRegion (b + 248#64) 8 ∗ memRegion (b + 240#64) 8 ∗ memRegion (b + 232#64) 8 ∗
        memRegion (b + 224#64) 8 ∗ memRegion (b + 216#64) 8 :=
    sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))
  have hin := sepConj_mono hBm (sepConj_mono hwr (sepConj_mono_left (Q := R) hpush))
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right hin)))) ?_
  xent

end Frame

/-! ## The cut table of region D -/

/-- A load the proof states itself, given to the stepper as an assumption. -/
theorem wpS_rd' [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

section Region

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- What region D fixes after `rule_body_at`: the ghost, the body and the frame word written for it (slot 23), the
state, image and fuel after the call, the values buffer's address. -/
structure DV (V : KView) where
  g : IRG V
  body : Handle
  w : BitVec 64
  σ2 : RState
  x2 : KImg V
  φ2 : Nat
  rs : BitVec 64

/-- `p = min rP (mI + 1)`: the recursor's leading arguments the rule takes. -/
def pD (a : IRA) : Nat := min a.rP (a.mI + 1)

/-- The values count `p + nfields`. -/
def LD {V : KView} (a : IRA) (d : DV V) : Nat := pD a + d.g.rl.nfields

/-- The frame after `movq %rax, 184(%rbp)`. -/
def DV.fr {V : KView} (d : DV V) : List (BitVec 64) := d.g.fr.set 23 d.w

inductive DCut (V : KView) where
  | ok (g : IRG V)
  | none (g : IRG V)
  | pm (d : DV V)
  | va (d : DV V) (cur : List (BitVec 32)) (i : Nat)
  | vm (d : DV V) (cur : List (BitVec 32))
  | vb (d : DV V) (cur : List (BitVec 32)) (j : Nat)
  | go (d : DV V) (cur : List (BitVec 32))
  | ret (v : Option Handle) (σ' : RState) (x' : KImg V) (φ' : Nat) (fr : List (BitVec 64)) (sp : BitVec 64)
      (Bm : SepProp)

/-- The memory of region D in the `rbp` form: the image's cells, the knot words at `φ`, the argument buffer, the
stack area below `sp`, the buffers `Bm`, the 27 frame words and the saved words at `b`, the caller's frame. -/
def DMem (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (φ : Nat) (sp : BitVec 64) (Bm : SepProp) (b : BitVec 64) (fr : List (BitVec 64)) : SepProp :=
  KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xc ∗ KnotWords x.S x.lim φ x.e ∗ BufCells x.a.buf x.a.vs ∗
    memRegion x.lo (sp.toNat - x.lo.toNat) ∗ (Bm ∗ (b ↦₆₄* fr) ∗ Push4 ra t b ∗ R)

/-- The registers at every cut of region D: `rbp` the frame base, `r14`, `r15`, DF, `Kept` as at the call. -/
def DRegs (t s : MachineData) : Prop :=
  s.regs.rbp.toBitVec = fb t ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- At `iota_rec__ret`: the answer in `rax`, the model's run done, the frame of 27 words, the buffers `Bm` between
`rsp` and `rbp`. -/
def RetPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (t : MachineData) (v : Option Handle) (σ' : RState)
    (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat) (fr : List (BitVec 64)) (sp : BitVec 64) (Bm : SepProp)
    (s : MachineData) : Prop :=
  DRegs t s ∧ s.regs.rsp.toBitVec = sp ∧ EntryT W K n x t ∧ x.lo.toNat ≤ sp.toNat ∧ sp.toNat ≤ (fb t).toNat ∧
    fr.length = 27 ∧ (Bm ⊢ memRegion sp ((fb t).toNat - sp.toNat)) ∧
    resOH v σ' s ∧ theRun W K n x x.σ = .ok (v, σ') ∧ KRep _ x.fe x' σ' ∧ KGeom _ x.x x' ∧
    x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img

/-- `XD` without its memory. -/
def XDp (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (t : MachineData) (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (s : MachineData) : Prop :=
  InPre W K n x t g s ∧ FrB x.a g ∧ MB x.a x.x.env t g ∧ MB2 g ∧ g.sp.toNat ≤ g.mb.toNat ∧
    x.lim.toNat ≤ g.sp.toNat ∧ theRun W K n x x.σ = RD W x g g.σc

/-- `XN` without its memory. -/
def XNp (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (t : MachineData) (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (s : MachineData) : Prop :=
  InPre W K n x t g s ∧ theRun W K n x x.σ = .ok (none, g.σc)

/-- The ghost facts after `rule_body_at` (no register): CD's facts of `d.g`, the call's answer. -/
def DG0 (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (t : MachineData) (d : DV (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : Prop :=
  FrB x.a d.g ∧ MB x.a x.x.env t d.g ∧ MB2 d.g ∧ d.g.sp.toNat ≤ d.g.mb.toNat ∧
    x.lim.toNat ≤ d.g.sp.toNat ∧ d.g.sp.toNat ≤ (fb t).toNat ∧ d.g.sp.toNat % 16 = 0 ∧ d.g.fr.length = 27 ∧
    FrE x.a d.g.fr ∧
    theRun W K n x x.σ = RD W x d.g d.g.σc ∧
    ruleBodyAtH x.fe (ruleBodyComputeF2 x.fe) (x.a.c, d.g.cj, x.a.us) d.g.σc = .ok (d.body, d.σ2) ∧
    d.w.toNat = d.body ∧ LiveE d.σ2.store d.body ∧
    KRep _ x.fe d.x2 d.σ2 ∧ KGeom _ x.x d.x2 ∧ x.σ.store.Ext d.σ2.store ∧ d.g.σc.store.Ext d.σ2.store ∧
    d.φ2 ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store d.σ2.store x.x.img d.x2.img

/-- The ghost facts at the copy loops: `DG0` and the buffer at `rs` below CD's `rsp`. -/
def DG (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (t : MachineData) (d : DV (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : Prop :=
  DG0 W K n x t d ∧ d.rs.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) = d.g.sp.toNat ∧ x.lim.toNat ≤ d.rs.toNat ∧ d.rs.toNat % 16 = 0

/-- At `pm`: `rsp` as at CD, `r12 = p`. -/
def PmPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (t : MachineData) (d : DV (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (s : MachineData) : Prop :=
  DRegs t s ∧ s.regs.rsp.toBitVec = d.g.sp ∧ s.regs.r12.toBitVec.toNat = pD x.a ∧ EntryT W K n x t ∧
    DG0 W K n x t d

/-- The registers at the copy loops: `rsp` the buffer, `r12 = p`, `r13 = nfields`. -/
def VPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (t : MachineData) (d : DV (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (s : MachineData) : Prop :=
  DRegs t s ∧ s.regs.rsp.toBitVec = d.rs ∧ s.regs.r12.toBitVec.toNat = pD x.a ∧
    s.regs.r13.toBitVec.toNat = d.g.rl.nfields ∧ EntryT W K n x t ∧ DG W K n x t d

/-- The memory at the copy loops: the cells `cur` at `rs` and their padding, the bytes of B and C, the margs
buffer, all between `rsp` and the frame. -/
def VMem (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)
    (d : DV (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (cur : List (BitVec 32)) : SepProp :=
  DMem W x R ra t d.x2 d.φ2 d.rs
    ((ConLecheX86.Prove.Store.pointsToWords32 d.rs cur ∗
      memRegion (d.rs + BitVec.ofNat 64 (4 * LD x.a d)) (ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) - 4 * LD x.a d)) ∗
      memRegion d.g.sp (d.g.mb.toNat - d.g.sp.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf d.g.mb d.g.mvs) (fb t) d.fr

def VaPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (t : MachineData) (d : DV (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (cur : List (BitVec 32)) (i : Nat) (s : MachineData) : Prop :=
  VPre W K n x t d s ∧ cur.length = LD x.a d ∧ i < pD x.a ∧ s.regs.rbx.toBitVec.toNat = i ∧
    s.regs.rsi.toBitVec = x.a.buf ∧ ∀ j < i, cur[j]? = x.a.vs[j]?

def VmPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (t : MachineData) (d : DV (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (cur : List (BitVec 32)) (s : MachineData) : Prop :=
  VPre W K n x t d s ∧ cur.length = LD x.a d ∧ ∀ i < pD x.a, cur[i]? = x.a.vs[i]?

def GoPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (t : MachineData) (d : DV (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (cur : List (BitVec 32)) (s : MachineData) : Prop :=
  VPre W K n x t d s ∧ cur.length = LD x.a d ∧ (∀ i < pD x.a, cur[i]? = x.a.vs[i]?) ∧
    ∀ k < d.g.rl.nfields, cur[pD x.a + k]? = d.g.mvs[d.g.cnP + k]?

def VbPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (t : MachineData) (d : DV (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (cur : List (BitVec 32)) (j : Nat) (s : MachineData) : Prop :=
  VPre W K n x t d s ∧ cur.length = LD x.a d ∧ j < d.g.rl.nfields ∧ s.regs.rbx.toBitVec.toNat = j ∧
    s.regs.rsi.toBitVec = d.g.mb + BitVec.ofNat 64 (4 * d.g.cnP) ∧
    s.regs.rdi.toBitVec = d.rs + BitVec.ofNat 64 (4 * pD x.a) ∧
    (∀ i < pD x.a, cur[i]? = x.a.vs[i]?) ∧ ∀ k < j, cur[pD x.a + k]? = d.g.mvs[d.g.cnP + k]?

def cuts (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (DCut (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab
    | .ok _ => "iota_rec__ok"
    | .none _ => "iota_rec__none"
    | .pm _ => "iota_rec__pmin"
    | .va .. => "iota_rec__va"
    | .vm .. => "iota_rec__vm"
    | .vb .. => "iota_rec__vb"
    | .go .. => "iota_rec__go"
    | .ret .. => "iota_rec__ret"
  pre
    | .ok g => XDp W K n x t g
    | .none g => XNp W K n x t g
    | .pm d => PmPre W K n x t d
    | .va d cur i => VaPre W K n x t d cur i
    | .vm d cur => VmPre W K n x t d cur
    | .vb d cur j => VbPre W K n x t d cur j
    | .go d cur => GoPre W K n x t d cur
    | .ret v σ' x' φ' fr sp Bm => RetPre W K n x t v σ' x' φ' fr sp Bm
  mem
    | .ok g => fun _ => SepProp.Satisfies
        (InMem W x R ra t g (memRegion g.sp (g.mb.toNat - g.sp.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs))
    | .none g => fun _ => SepProp.Satisfies (InMem W x R ra t g (memRegion g.sp ((fb t).toNat - g.sp.toNat)))
    | .pm d => fun _ => SepProp.Satisfies (DMem W x R ra t d.x2 d.φ2 d.g.sp
        (memRegion d.g.sp (d.g.mb.toNat - d.g.sp.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf d.g.mb d.g.mvs) (fb t) d.fr)
    | .va d cur _ => fun _ => SepProp.Satisfies (VMem W x R ra t d cur)
    | .vm d cur => fun _ => SepProp.Satisfies (VMem W x R ra t d cur)
    | .vb d cur _ => fun _ => SepProp.Satisfies (VMem W x R ra t d cur)
    | .go d cur => fun _ => SepProp.Satisfies (VMem W x R ra t d cur)
    | .ret _ _ x' φ' fr sp Bm => fun _ => SepProp.Satisfies (DMem W x R ra t x' φ' sp Bm (fb t) fr)
  meas
    | .ok g => fun _ => pD x.a + g.rl.nfields + 6
    | .none _ => fun _ => 1
    | .pm d => fun _ => pD x.a + d.g.rl.nfields + 5
    | .va d _ i => fun _ => (pD x.a - i) + d.g.rl.nfields + 4
    | .vm d _ => fun _ => d.g.rl.nfields + 3
    | .vb d _ j => fun _ => d.g.rl.nfields - j + 1
    | .go .. => fun _ => 1
    | .ret .. => fun _ => 0

/-- What `EntryT` gives of the stack: the area, the entry `rsp` above the frame. -/
theorem entryT_stack {n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA} {t : MachineData} (h : EntryT W K n x t) :
    StackArea x.lo t.regs.rsp.toBitVec ∧ x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat := by
  obtain ⟨_, _, ⟨⟨_, _, _, _, _, _, hlo, _⟩, _⟩, ⟨_, _, harea⟩, hlim⟩ := h
  exact ⟨harea, by lia⟩

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 4000000 in
theorem r_ret {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : Option Handle) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat)
    (fr : List (BitVec 64)) (sp : BitVec 64) (Bm : SepProp) :
    (cuts W K n x R ra t).Region (Post W K n x R ra t) (.ret v σ' x' φ' fr sp Bm) := by
  xenter hk
  obtain ⟨⟨hbp, h14, h15, hdf, hkept⟩, hsp, hT, hlo, hsr, hfr, hBm, hres, hmod, hrep, hgeo, hext, hφ, hext_pk⟩ := hpre
  obtain ⟨harea, hslack⟩ := entryT_stack W K hT
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; lia)
  have hfw : WrOK s.regs.rbp.toBitVec 256 := by
    rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecD.frame_wr harea hfbn (by lia)
  have hb256 : (fb t).toNat + 256 ≤ 2 ^ 64 := by have := harea.2.1; lia
  simp only [DMem, Push4]
  rw [← hbp]
  rw [← hbp] at hsr hBm hb256
  xrun hk
  xend
  unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC
  rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ v σ' x' φ' ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨hmod, hres, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  · show s.regs.rbp.toBitVec + 256#64 = t.regs.rsp.toBitVec + 8#64
    rw [hbp, fb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · have e : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 248#64 := by rw [hbp, fb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e]
    simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell] at hm ⊢
    refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (close_mem (ra := ra.toBitVec) (w1 := t.regs.rbx.toBitVec)
      (w2 := t.regs.rbp.toBitVec) (w3 := t.regs.r12.toBitVec) (w4 := t.regs.r13.toBitVec) hfr hBm hlo hsr hb256)) hm
    show _ ⊢ _ ∗ _ ∗ (BufCells x.a.buf x.a.vs) ∗ _
    xent

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 4000000 in
theorem r_none {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    (cuts W K n x R ra t).Region (Post W K n x R ra t) (.none g) := by
  xenter hk
  obtain ⟨⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe⟩, hmod⟩ := hpre
  simp only [InMem, Frame]
  rw [saved_eq (b := s.regs.rbp.toBitVec) hbp, ← hbp]
  xrun hk
  xcut (.ret none g.σc g.xc g.φc g.fr g.sp (memRegion g.sp ((fb t).toNat - g.sp.toNat)))
  · exact ⟨⟨hbp, h14, h15, hdf, hkept⟩, hsp, hT, hlo, hsf, hfr, SepProp.entails_refl _, rfl, hmod, hrep, hgeo,
      hext, hφ, hext_pk⟩
  · simp only [DMem]
    rw [← hbp]
    xsep hm

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 8000000 in
theorem r_ok {k : Nat} (hk : XInfixAt code k) (n nd : Nat) (hnd : nd ≤ 65536)
    (hrba : (ruleBodyAtK W nd).Meets 0 (Kraken.Labels.label! "rule_body_at"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData) (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    (cuts W K n x R ra t).Region (ConLecheX86.F2.Prove.F7.IotaRec.Post W K n x R ra t) (.ok g) := by
  xenter hk
  obtain ⟨⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩, hfb, hmb,
    hmb2, hspmb, hlim, hrun⟩ := hpre
  have hT0 := hT
  obtain ⟨_, _, ⟨⟨hS, hB, hregs, -, -, hφt, hslack, -⟩, -⟩, ⟨hacc, -, harea⟩, hlimt⟩ := hT0
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; lia)
  have hfw : WrOK s.regs.rbp.toBitVec 256 := by
    rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecD.frame_wr harea hfbn (by lia)
  obtain ⟨hrdi, hrsi, hrdx, hrcx, hr8, hr9, hbuf, hls, hmI, hcn, hdty, hrn, hisn, hfire⟩ := hregs
  have hfe0 := hfe
  obtain ⟨hs0, hs1, hs2, hs3, hs5, hs6, hs7, hs24⟩ := hfe
  obtain ⟨hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16⟩ := id hfb
  obtain ⟨hCj, hrule, hfind, hmlen, hmvlen, hmvs, hlive, happ, hview, hargsacc, hext1, hmbfb⟩ := id hmb
  obtain ⟨hrarea, hRa, hcrec, -⟩ := hra
  have hgenv : g.xc.env = x.x.env := hgeo.2.2.1
  have henv : EnvRep g.σc.store x.fe g.xc.img x.x.env := hgenv ▸ hrep.2.2.1.1
  have hacce : EnvAcc x.x.env := hacc.2.2.1
  obtain ⟨hlimw, hbw, hrdA⟩ := recArea_facts henv hacce hrarea
  have hro : g.ro + 1 < g.aws.length := by have := hcrec.1; lia
  have hvc : g.σc.store.viewE? g.H = some (.const g.cj g.usj) := hext1.viewE? hview
  obtain ⟨hw1, hH4, hH32, hu32, hcj32, hcjN⟩ := const_facts hrep.1 hvc
  have hlen : g.xc.img.us.length = x.x.img.us.length := hgeo.1.1
  have hR0 : g.fr.getD 0 0#64 = x.a.base + BitVec.ofNat 64 (8 * g.ro) := hs0.trans hRa
  have haddrE : x.a.base + BitVec.ofNat 64 (8 * (g.ro + 1)) = g.fr.getD 0 0#64 + 8#64 := by
    rw [hR0]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hH11 : (g.fr.getD 11 0#64).toNat = g.H := hs11
  have haddrA : x.B + BitVec.ofNat 64 (4 * (g.H + 2)) = s.regs.r15.toBitVec + g.fr.getD 11 0#64 * 4#64 + 8#64 := by
    rw [h15, hB]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hH11]; lia
  have hrdE : RdOK (g.fr.getD 0 0#64 + 8#64) 4 := by
    rw [← haddrE]; exact rd_at hrdA (by lia) (by lia)
  have hrdA2 : RdOK (s.regs.r15.toBitVec + g.fr.getD 11 0#64 * 4#64 + 8#64) 4 := by
    rw [← haddrA]
    exact rd_at ((hlen ▸ hacc.1.2.1 : RdOK x.B (4 * g.xc.img.us.length))) (by lia) (by lia)
  obtain ⟨restE, hE⟩ := env_split x.S (hgenv ▸ hrarea : ConLecheX86.Prove.F7.IotaRec.RecArea g.xc.env x.a.base g.aws g.alim)
  have hHi : g.H + 2 < g.xc.img.us.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) _) hH4
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, KCells, StoreCells2]
  rw [saved_eq (b := s.regs.rbp.toBitVec) hbp, ← hbp]
  erw [ConLecheX86.F2.Prove.F7.KView.withEnv_envCells]
  rw [hE, words_cell x.a.base g.aws (g.ro + 1) hro, haddrE, X86WP.Heap.WordList.words32_cell x.B g.xc.img.us (g.H + 2) hHi,
    haddrA]
  xrun hk
  have hcsN : IsName g.σc.store x.a.c := by
    obtain ⟨v, hv⟩ := hisn; rw [hcn]; exact ⟨v, hext.node? hv⟩
  have hus : (g.σc.store.viewLs? x.a.us).isSome := by
    unfold Store.lsLen? at hls
    obtain ⟨L, hL, -⟩ := Option.map_eq_some_iff.mp hls
    rw [hext.viewLs? hL]; rfl
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h1 := harea.below (n := t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8) (by unfold cStackSlack at hslack; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8) =
      s.regs.rsp.toBitVec - 8#64 by
        rw [hsp]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := g.sp.isLt; unfold cStackSlack at hslack; lia] at h1
  xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le (ConLecheX86.F2.Prove.F7.KView.withEnv W) hrba (Nat.le_refl _)) with
    (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x g.xc g.σc g.φc (⟨x.a.c, g.cj, x.a.us⟩ : RBK)) (frame := F1)
  case F1 =>
    exact BufCells x.a.buf x.a.vs ∗ ((memRegion g.sp (g.mb.toNat - g.sp.toNat) ∗ BufCells g.mb g.mvs ∗
      memRegion (g.mb + BitVec.ofNat 64 (4 * g.mvs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length - 4 * g.mvs.length)) ∗
      (s.regs.rbp.toBitVec ↦₆₄* g.fr) ∗ Push4 ra t s.regs.rbp.toBitVec ∗ R)
  case hmem =>
    simp only [KAt, KCells, StoreCells2]
    erw [ConLecheX86.F2.Prove.F7.KView.withEnv_envCells]
    rw [hE, words_cell x.a.base g.aws (g.ro + 1) hro, haddrE, X86WP.Heap.WordList.words32_cell x.B g.xc.img.us (g.H + 2) hHi,
      haddrA, hsp,
      show g.fr.getD 0 0#64 + 8#64 + 8#64 = g.fr.getD 0 0#64 + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.r15.toBitVec + g.fr.getD 11 0#64 * 4#64 + 8#64 + 4#64 =
        s.regs.r15.toBitVec + g.fr.getD 11 0#64 * 4#64 + 12#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    refine ⟨?_, ?_, hs2, hcsN, hcjN, hus⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.aws.getD (g.ro + 1) 0#64))).toNat = x.a.c
      rw [zx_fld, hcn]; exact hcrec.2.1
    · show (BitVec.setWidth 64 (g.xc.img.us.getD (g.H + 2) 0#32)).toNat = g.cj
      exact unit_val hw1 hcj32
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hslack
  case hneed => show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; unfold cStackSlack at hslack; lia
  case hacc => exact hacc.of_geom hgeo
  case hxacc => trivial
  case harea => exact harea'
  case hal => rw [hsp]; exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
    exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb (any_absorb (any_absorb (any_absorb hm'))))
  case hret =>
    intro s1 v1 σ2 x2 φ2 hm1 hres1 hrep2 hgeo2 hext2 hφ2 hext2_pk
    have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
    have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS']; exact hacc.1.1
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS']]
    have hv32 : (v1 : Nat) < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hres1.2
    have hwv : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1 := by
      have h0 : s1.regs.rax.toBitVec.toNat = v1 := hres1.1
      simp only [BitVec.toNat_setWidth]
      rw [h0, Nat.mod_eq_of_lt hv32, Nat.mod_eq_of_lt (Nat.lt_trans hv32 (by decide))]
    have h6 : ∀ v : BitVec 64, ((g.fr.set 23 v).getD 6 0#64).toNat = x.a.mI := fun v => by
      rw [getD_set_ne2 (by decide)]; exact hs6
    have h7 : ∀ v : BitVec 64, ((g.fr.set 23 v).getD 7 0#64).toNat = x.a.rP := fun v => by
      rw [getD_set_ne2 (by decide)]; exact hs7
    have hmI1 : x.a.mI + 1 < 2 ^ 64 := by have := hbuf.2.2.1; lia
    xrun hk
    all_goals (
      rename_i hbr
      xcut (.pm ⟨g, v1, BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec), σ2, x2, φ2, g.sp⟩)
      case pre =>
        refine ⟨⟨hbp, h14, h15, rfl, hkept⟩, hsp, ?_, hT, ⟨hfb, hmb, hmb2, hspmb, hlim, hsf, hal, hfr, hfe0, hrun, hm1, hwv,
          hres1.2, hrep2, hgeo.trans hgeo2, hext.trans hext2, hext2, Nat.le_trans hφ2 hφ,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk⟩⟩
        first
          | exact ConLecheX86.Prove.F7.IotaRecD.p_jbe (h6 _) (h7 _) hmI1 hbr
          | exact ConLecheX86.Prove.F7.IotaRecD.p_lt (h6 _) (h7 _) hmI1 hbr
      case mem =>
        simp only [DMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, ConLecheX86.Prove.F7.IotaRec.Buf, DV.fr]
        rw [← hbp]
        rw [hS', hsp] at hm
        xsep hm
      all_goals lia)

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 8000000 in
theorem r_pm {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp)
    (ra : Int64) (t : MachineData) (d : DV (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    (cuts W K n x R ra t).Region (ConLecheX86.F2.Prove.F7.IotaRec.Post W K n x R ra t) (.pm d) := by
  xenter hk
  obtain ⟨⟨hbp, h14, h15, hdf, hkept⟩, hsp, hr12, hT, hdg0⟩ := hpre
  have hT0 := hT
  obtain ⟨_, _, ⟨⟨hS, hB, hregs, -, -, hφt, hslack, -⟩, -⟩, ⟨hacc, -, harea⟩, hlimt⟩ := hT0
  obtain ⟨hfb, hmb, hmb2, hspmb, hlim, hsf, hal, hfr, hfe, hrun, hbody, hwb, hlb, hrep2, hgeo2, hext2, hext2c,
    hφ2, hext2c_pk⟩ := id hdg0
  obtain ⟨hrdi, hrsi, hrdx, hrcx, hr8, hr9, hbuf, hls, hmI, hcn, hdty, hrn, hisn, hfire⟩ := hregs
  obtain ⟨hs0, hs1, hs2, hs3, hs5, hs6, hs7, hs24⟩ := hfe
  obtain ⟨hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16⟩ := hfb
  obtain ⟨hCj, hrule, hfind, hmlen, hmvlen, hmvs, hlive, happ, hview, hargsacc, hext1, hmbfb⟩ := id hmb
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; lia)
  have hfw : WrOK s.regs.rbp.toBitVec 256 := by
    rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecD.frame_wr harea hfbn (by unfold cStackSlack at hslack; lia)
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS']; exact hacc.1.1
  simp only [DMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, ConLecheX86.Prove.F7.IotaRec.Buf, DV.fr]
  rw [← hbp, show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS']]
  have hp : s.regs.r12.toBitVec.toNat = pD x.a := hr12
  have h14' : ((d.g.fr.set 23 d.w).getD 14 0#64).toNat = d.g.rl.nfields := by
    rw [getD_set_ne2 (by decide)]; exact hs14
  have h3' : (d.g.fr.set 23 d.w).getD 3 0#64 = x.a.buf := by rw [getD_set_ne2 (by decide)]; exact hs3
  have hnf32 : d.g.rl.nfields < 2 ^ 32 := by rw [← hrule.2.2.1]; exact Nat.mod_lt _ (by decide)
  have hvs32 : x.a.vs.length < 2 ^ 32 := hbuf.2.2.1
  have hpv : pD x.a ≤ x.a.vs.length := by unfold pD; lia
  have hL : pD x.a + d.g.rl.nfields < 2 ^ 60 := by lia
  have hLD : LD x.a d = pD x.a + d.g.rl.nfields := rfl
  have hrcx : (s.regs.r12.toBitVec + (d.g.fr.set 23 d.w).getD 14 0#64) * 4#64 + 15#64 &&& 18446744073709551600#64 =
      BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d)) := by
    rw [rnd_mask _ _ (by rw [hp, h14']; exact hL), hp, h14']; rfl
  have hrnd : 4 * LD x.a d ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) ∧ ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) % 16 = 0 ∧ ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) < 2 ^ 62 := by
    unfold ConLecheX86.Prove.F7.IotaRec.rnd16; lia
  xrun hk
  all_goals first
    | (xend
       unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
       exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (by xanyR hm))
    | (have hg2 : BitVec.ult (s.regs.rsp.toBitVec - x.lim)
           ((s.regs.r12.toBitVec + (d.g.fr.set 23 d.w).getD 14 0#64) * 4#64 + 15#64 &&& 18446744073709551600#64) =
           false := by assumption
       rw [hrcx] at hg2 ⊢
       have hg2' : ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) ≤ d.g.sp.toNat - x.lim.toNat := by
         simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat,
           hsp] at hg2
         have := d.g.sp.isLt; have := x.lim.isLt
         rw [Nat.mod_eq_of_lt (by lia : ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) < 2 ^ 64)] at hg2
         lia
       obtain ⟨rs, hrs⟩ : ∃ rs, rs = d.g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d)) := ⟨_, rfl⟩
       have hrsN : rs.toNat = d.g.sp.toNat - ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) := by
         rw [hrs, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) < 2 ^ 64)]
         have := d.g.sp.isLt; lia
       have hcat := ConLecheX86.Prove.F7.IotaRecD.region_cat (a := rs) (c := rs + BitVec.ofNat 64 (4 * LD x.a d)) (i := 4 * LD x.a d)
         (j := ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) - 4 * LD x.a d) rfl (by lia)
       rw [show 4 * LD x.a d + (ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) - 4 * LD x.a d) = ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) by lia] at hcat
       have hreg : memRegion x.lo (d.g.sp.toNat - x.lo.toNat) = memRegion x.lo (rs.toNat - x.lo.toNat) ∗
           (memRegion rs (4 * LD x.a d) ∗ memRegion (rs + BitVec.ofNat 64 (4 * LD x.a d))
             (ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) - 4 * LD x.a d)) := by
         rw [memRegion_split_below (n := ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d)) (by unfold cStackSlack at hslack; lia), sepConj_comm,
           ← hrs, ← hcat, hrsN]
       refine ConLecheX86.Prove.F7.IotaRecD.exitS_exP (Q := fun cur => VMem W x R ra t { d with rs := rs } cur)
         (φ := fun cur => cur.length = LD x.a d) ?_ ?_
       · refine ex_cells (a := rs) (k := LD x.a d)
           (Rest := KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B d.x2 ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗
             (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 d.φ2 ∗ (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
             BufCells x.a.buf x.a.vs ∗ memRegion x.lo (rs.toNat - x.lo.toNat) ∗
             memRegion (rs + BitVec.ofNat 64 (4 * LD x.a d)) (ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) - 4 * LD x.a d) ∗
             (memRegion d.g.sp (d.g.mb.toNat - d.g.sp.toNat) ∗ BufCells d.g.mb d.g.mvs ∗
               memRegion (d.g.mb + BitVec.ofNat 64 (4 * d.g.mvs.length))
                 (ConLecheX86.Prove.F7.IotaRec.rnd16 d.g.mvs.length - 4 * d.g.mvs.length)) ∗
             s.regs.rbp.toBitVec ↦₆₄* d.g.fr.set 23 d.w ∗ Push4 ra t s.regs.rbp.toBitVec ∗ R)
           (by lia) ?_ ?_
         · rw [hreg]; xent
         · intro cur _
           simp only [VMem, DMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, ConLecheX86.Prove.F7.IotaRec.Buf, DV.fr, LD]
           rw [← hbp, ← hS']
           xent
       · intro cur hcur
         have e1 : rs.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) = d.g.sp.toNat := by rw [hrsN]; lia
         have e2 : x.lim.toNat ≤ rs.toNat := by rw [hrsN]; lia
         have e3 : rs.toNat % 16 = 0 := by rw [hrsN]; lia
         have e4 : s.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d)) = rs := by
           rw [hsp, hrs]
         first
         | (have hz : 0#64 = s.regs.r12.toBitVec := by first | assumption | exact Eq.symm (by assumption)
            have hp0 : pD x.a = 0 := by rw [← hp, ← hz]; rfl
            xcut (.vm { d with rs := rs } cur)
            case pre =>
              exact ⟨⟨⟨hbp, h14, h15, hdf, hkept⟩, e4, hp, h14', hT, ⟨hdg0, e1, e2, e3⟩⟩, hcur,
                fun j hj => absurd hj (by lia)⟩
            case mem => exact hm
            all_goals lia)
         | (have hz : (0#64 == s.regs.r12.toBitVec) = false := by assumption
            have hp0 : 0 < pD x.a := by
              refine Nat.pos_of_ne_zero fun h => ?_
              have : (0#64) = s.regs.r12.toBitVec := by apply BitVec.eq_of_toNat_eq; rw [hp, h]; rfl
              rw [← this] at hz; exact absurd hz (by decide)
            xcut (.va { d with rs := rs } cur 0)
            case pre =>
              exact ⟨⟨⟨hbp, h14, h15, hdf, hkept⟩, e4, hp, h14', hT, ⟨hdg0, e1, e2, e3⟩⟩, hcur,
                hp0, rfl, h3', fun j hj => absurd hj (Nat.not_lt_zero _)⟩
            case mem => exact hm
            all_goals lia))

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 8000000 in
theorem r_va {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp)
    (ra : Int64) (t : MachineData) (d : DV (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (cur : List (BitVec 32)) (i : Nat) :
    (cuts W K n x R ra t).Region (ConLecheX86.F2.Prove.F7.IotaRec.Post W K n x R ra t) (.va d cur i) := by
  xenter hk
  obtain ⟨⟨⟨hbp, h14, h15, hdf, hkept⟩, hsp, hr12, hr13, hT, hdg⟩, hlen, hi, hbx, hsi, hcp⟩ := hpre
  obtain ⟨hdg0, hrsL, hlimrs, hrs16⟩ := id hdg
  obtain ⟨_, _, ⟨⟨hS, hB, hregs, -, -, hφt, hslack, hneed⟩, -⟩, ⟨hacc, hbacc, harea⟩, hlimt⟩ := id hT
  obtain ⟨hfb, hmb, hmb2, hspmb, hlim, hsf, hal, hfr, hfe, hrun, hbody, hwb, hlb, hrep2, hgeo2, hext2, hext2c,
    hφ2, hext2c_pk⟩ := id hdg0
  obtain ⟨hrdi, hrsi, hrdx, hrcx, hr8, hr9, hbuf, hls, hmI, hcn, hdty, hrn, hisn, hfire⟩ := hregs
  obtain ⟨hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16⟩ := hfb
  obtain ⟨hCj, hrule, hfind, hmlen, hmvlen, hmvs, hlive, happ, hview, hargsacc, hext1, hmbfb⟩ := id hmb
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; lia)
  have hfw : WrOK s.regs.rbp.toBitVec 256 := by
    rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecD.frame_wr harea hfbn (by unfold cStackSlack at hslack; lia)
  have hvs32 : x.a.vs.length < 2 ^ 32 := hbuf.2.2.1
  have hpv : pD x.a ≤ x.a.vs.length := by unfold pD; lia
  have hLD : LD x.a d = pD x.a + d.g.rl.nfields := rfl
  have hlors : x.lo.toNat ≤ d.rs.toNat := by unfold cStackSlack at hslack; lia
  simp only [VMem, DMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, ConLecheX86.Prove.F7.IotaRec.Buf, DV.fr, LD, BufCells]
  rw [← hbp]
  have hip : i < pD x.a := hi
  have hr4 : (s.regs.rbx.toBitVec * 4#64).toNat = 4 * i := by
    rw [BitVec.toNat_mul, hbx]; simp only [BitVec.toNat_ofNat]; lia
  have hk1 : (s.regs.rsi.toBitVec + s.regs.rbx.toBitVec * 4#64 - x.a.buf).toNat = 4 * i := by
    rw [hsi, X86WP.bv_add_sub_cancel_left, hr4]
  refine wpS_rd' (ConLecheX86.Prove.Store.MemRd.of_words32_in (a := x.a.buf) (vs := x.a.vs) (by xent) hk1
    (by lia) (by lia)) (fun hr => ?_)
  have hacc1 : RdOK (s.regs.rsi.toBitVec + s.regs.rbx.toBitVec * 4#64) 4 :=
    RdOK.within hbacc (by rw [hk1]; lia)
  have hk2 : (s.regs.rsp.toBitVec + s.regs.rbx.toBitVec * 4#64 - d.rs).toNat = 4 * i := by
    rw [hsp, X86WP.bv_add_sub_cancel_left, hr4]
  have hea2 : (s.regs.rsp.toBitVec + s.regs.rbx.toBitVec * 4#64).toNat = d.rs.toNat + 4 * i := by
    have hr16 : 4 * LD x.a d ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; lia
    rw [hsp, BitVec.toNat_add, hr4]; have := d.g.sp.isLt; lia
  have hacc2 : WrOK (s.regs.rsp.toBitVec + s.regs.rbx.toBitVec * 4#64) 4 := by
    have hr16 : 4 * LD x.a d ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; lia
    refine harea.2.2.within ?_
    have := x.lo.isLt
    rw [BitVec.toNat_sub, hea2]
    lia
  have hi4 : 4 * i / 4 = i := by lia
  have hbx' : (s.regs.rbx.toBitVec + 1#64).toNat = i + 1 := by
    rw [BitVec.toNat_add, hbx]; simp only [BitVec.toNat_ofNat]; lia
  have hlen' : (cur.set i (x.a.vs.getD i 0#32)).length = LD x.a d := by rw [List.length_set]; exact hlen
  have hcp' : ∀ j < i + 1, (cur.set i (x.a.vs.getD i 0#32))[j]? = x.a.vs[j]? := fun j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · rw [List.getElem?_set_ne (by lia)]; exact hcp j hj
    · subst hj
      rw [List.getElem?_set_self (by lia), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by lia : j < x.a.vs.length)]
      rfl
  xrun hk
  all_goals first
    | (have hne : (s.regs.rbx.toBitVec + 1#64 == s.regs.r12.toBitVec) = false := by assumption
       have hip' : i + 1 < pD x.a := by
         have : i + 1 ≠ pD x.a := by
           intro he; apply absurd hne; simp only [beq_iff_eq, Bool.not_eq_false]
           apply BitVec.eq_of_toNat_eq; lia
         lia
       xcut (.va d (cur.set i (x.a.vs.getD i 0#32)) (i + 1))
       case pre =>
         exact ⟨⟨⟨hbp, h14, h15, hdf, hkept⟩, hsp, hr12, hr13, hT, hdg⟩, hlen', hip', hbx', hsi, hcp'⟩
       case mem =>
         rw [hk2, hi4] at hm
         simp only [VMem, DMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, ConLecheX86.Prove.F7.IotaRec.Buf, DV.fr, LD, BufCells]
         rw [← hbp]
         xsep hm
       all_goals lia)
    | (have heq : s.regs.rbx.toBitVec + 1#64 = s.regs.r12.toBitVec := by assumption
       have hiP : i + 1 = pD x.a := by have := congrArg BitVec.toNat heq; lia
       xcut (.vm d (cur.set i (x.a.vs.getD i 0#32)))
       case pre =>
         exact ⟨⟨⟨hbp, h14, h15, hdf, hkept⟩, hsp, hr12, hr13, hT, hdg⟩, hlen', fun j hj => hcp' j (by lia)⟩
       case mem =>
         rw [hk2, hi4] at hm
         simp only [VMem, DMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, ConLecheX86.Prove.F7.IotaRec.Buf, DV.fr, LD, BufCells]
         rw [← hbp]
         xsep hm
       all_goals lia)

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 8000000 in
theorem r_vm {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp)
    (ra : Int64) (t : MachineData) (d : DV (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (cur : List (BitVec 32)) :
    (cuts W K n x R ra t).Region (ConLecheX86.F2.Prove.F7.IotaRec.Post W K n x R ra t) (.vm d cur) := by
  xenter hk
  obtain ⟨⟨⟨hbp, h14, h15, hdf, hkept⟩, hsp, hr12, hr13, hT, hdg⟩, hlen, hcp⟩ := hpre
  obtain ⟨hdg0, hrsL, hlimrs, hrs16⟩ := id hdg
  obtain ⟨_, _, ⟨⟨hS, hB, hregs, -, -, hφt, hslack, hneed⟩, -⟩, ⟨hacc, hbacc, harea⟩, hlimt⟩ := id hT
  obtain ⟨hfb, hmb, hmb2, hspmb, hlim, hsf, hal, hfr, hfe, hrun, hbody, hwb, hlb, hrep2, hgeo2, hext2, hext2c,
    hφ2, hext2c_pk⟩ := id hdg0
  obtain ⟨hrdi, hrsi, hrdx, hrcx, hr8, hr9, hbuf, hls, hmI, hcn, hdty, hrn, hisn, hfire⟩ := hregs
  obtain ⟨hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16⟩ := hfb
  obtain ⟨hCj, hrule, hfind, hmlen, hmvlen, hmvs, hlive, happ, hview, hargsacc, hext1, hmbfb⟩ := id hmb
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; lia)
  have hfw : WrOK s.regs.rbp.toBitVec 256 := by
    rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecD.frame_wr harea hfbn (by unfold cStackSlack at hslack; lia)
  have hvs32 : x.a.vs.length < 2 ^ 32 := hbuf.2.2.1
  have hpv : pD x.a ≤ x.a.vs.length := by unfold pD; lia
  have hLD : LD x.a d = pD x.a + d.g.rl.nfields := rfl
  have hlors : x.lo.toNat ≤ d.rs.toNat := by unfold cStackSlack at hslack; lia
  simp only [VMem, DMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, ConLecheX86.Prove.F7.IotaRec.Buf, DV.fr, LD, BufCells]
  rw [← hbp]
  have ersi : (d.g.fr.set 23 d.w).getD 15 0#64 + (d.g.fr.set 23 d.w).getD 13 0#64 * 4#64 =
      d.g.mb + BitVec.ofNat 64 (4 * d.g.cnP) := by
    show (d.g.fr.set 23 d.w).getD 15 0#64 + (d.g.fr.set 23 d.w).getD 13 0#64 * 4#64 =
      d.g.mb + BitVec.ofNat 64 (4 * d.g.cnP)
    rw [getD_set_ne2 (by decide), getD_set_ne2 (by decide)]
    have e15 : d.g.fr.getD 15 0#64 = d.g.mb := hs15
    have e13 : (d.g.fr.getD 13 0#64).toNat = d.g.cnP := hs13
    have hr16 : 4 * d.g.mvs.length ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 d.g.mvs.length := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; lia
    rw [e15]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, e13]
    have := d.g.mb.isLt; have := (fb t).isLt
    lia
  have erdi : s.regs.rsp.toBitVec + s.regs.r12.toBitVec * 4#64 = d.rs + BitVec.ofNat 64 (4 * pD x.a) := by
    show s.regs.rsp.toBitVec + s.regs.r12.toBitVec * 4#64 = d.rs + BitVec.ofNat 64 (4 * pD x.a)
    rw [hsp]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hr12]; simp only [BitVec.toNat_ofNat]; lia
  xrun hk
  all_goals first
    | (have hz : 0#64 = s.regs.r13.toBitVec := by first | assumption | exact Eq.symm (by assumption)
       have hn0 : d.g.rl.nfields = 0 := by rw [← hr13, ← hz]; rfl
       xcut (.go d cur)
       case pre =>
         exact ⟨⟨⟨hbp, h14, h15, hdf, hkept⟩, hsp, hr12, hr13, hT, hdg⟩, hlen, hcp, fun k hk => absurd hk (by lia)⟩
       case mem =>
         simp only [VMem, DMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, ConLecheX86.Prove.F7.IotaRec.Buf, DV.fr, LD, BufCells]
         rw [← hbp]
         xsep hm
       all_goals lia)
    | (have hz : (0#64 == s.regs.r13.toBitVec) = false := by assumption
       have hn0 : 0 < d.g.rl.nfields := by
         refine Nat.pos_of_ne_zero fun h => ?_
         have : (0#64) = s.regs.r13.toBitVec := by apply BitVec.eq_of_toNat_eq; rw [hr13, h]; rfl
         rw [← this] at hz; exact absurd hz (by decide)
       xcut (.vb d cur 0)
       case pre =>
         exact ⟨⟨⟨hbp, h14, h15, hdf, hkept⟩, hsp, hr12, hr13, hT, hdg⟩, hlen, hn0, rfl, ersi, erdi, hcp,
           fun k hk => absurd hk (Nat.not_lt_zero _)⟩
       case mem =>
         simp only [VMem, DMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, ConLecheX86.Prove.F7.IotaRec.Buf, DV.fr, LD, BufCells]
         rw [← hbp]
         xsep hm
       all_goals lia)

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 8000000 in
theorem r_vb {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp)
    (ra : Int64) (t : MachineData) (d : DV (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (cur : List (BitVec 32)) (j : Nat) :
    (cuts W K n x R ra t).Region (ConLecheX86.F2.Prove.F7.IotaRec.Post W K n x R ra t) (.vb d cur j) := by
  xenter hk
  obtain ⟨⟨⟨hbp, h14, h15, hdf, hkept⟩, hsp, hr12, hr13, hT, hdg⟩, hlen, hj, hbx, hsi, hdi, hcp, hcq⟩ := hpre
  obtain ⟨hdg0, hrsL, hlimrs, hrs16⟩ := id hdg
  obtain ⟨_, _, ⟨⟨hS, hB, hregs, -, -, hφt, hslack, hneed⟩, -⟩, ⟨hacc, hbacc, harea⟩, hlimt⟩ := id hT
  obtain ⟨hfb, hmb, hmb2, hspmb, hlim, hsf, hal, hfr, hfe, hrun, hbody, hwb, hlb, hrep2, hgeo2, hext2, hext2c,
    hφ2, hext2c_pk⟩ := id hdg0
  obtain ⟨hrdi, hrsi, hrdx, hrcx, hr8, hr9, hbuf, hls, hmI, hcn, hdty, hrn, hisn, hfire⟩ := hregs
  obtain ⟨hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16⟩ := hfb
  obtain ⟨hCj, hrule, hfind, hmlen, hmvlen, hmvs, hlive, happ, hview, hargsacc, hext1, hmbfb⟩ := id hmb
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; lia)
  have hfw : WrOK s.regs.rbp.toBitVec 256 := by
    rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecD.frame_wr harea hfbn (by unfold cStackSlack at hslack; lia)
  have hvs32 : x.a.vs.length < 2 ^ 32 := hbuf.2.2.1
  have hpv : pD x.a ≤ x.a.vs.length := by unfold pD; lia
  have hLD : LD x.a d = pD x.a + d.g.rl.nfields := rfl
  have hlors : x.lo.toNat ≤ d.rs.toNat := by unfold cStackSlack at hslack; lia
  simp only [VMem, DMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, ConLecheX86.Prove.F7.IotaRec.Buf, DV.fr, LD, BufCells]
  rw [← hbp]
  have hjn : j < d.g.rl.nfields := hj
  have hnf32 : d.g.rl.nfields < 2 ^ 32 := by rw [← hrule.2.2.1]; exact Nat.mod_lt _ (by decide)
  have hr4 : (s.regs.rbx.toBitVec * 4#64).toNat = 4 * j := by
    rw [BitVec.toNat_mul, hbx]; simp only [BitVec.toNat_ofNat]; lia
  have hk1 : (s.regs.rsi.toBitVec + s.regs.rbx.toBitVec * 4#64 - d.g.mb).toNat = 4 * (d.g.cnP + j) := by
    have hr16 : 4 * d.g.mvs.length ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 d.g.mvs.length := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; lia
    rw [hsi, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, hr4, BitVec.toNat_ofNat]
    have := d.g.mb.isLt; have := (fb t).isLt
    lia
  refine wpS_rd' (ConLecheX86.Prove.Store.MemRd.of_words32_in (a := d.g.mb) (vs := d.g.mvs) (by xent) hk1
    (by lia) (by lia)) (fun hr => ?_)
  have hacc1 : RdOK (s.regs.rsi.toBitVec + s.regs.rbx.toBitVec * 4#64) 4 := by
    have hr16 : 4 * d.g.mvs.length ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 d.g.mvs.length := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; lia
    have hea : (s.regs.rsi.toBitVec + s.regs.rbx.toBitVec * 4#64).toNat = d.g.mb.toNat + 4 * (d.g.cnP + j) := by
      have h1 := hk1
      rw [BitVec.toNat_sub] at h1
      have := d.g.mb.isLt; have := (s.regs.rsi.toBitVec + s.regs.rbx.toBitVec * 4#64).isLt; lia
    refine RdOK.within_wr harea.2.2 ?_
    have := x.lo.isLt
    rw [BitVec.toNat_sub, hea]
    lia
  have hk2 : (s.regs.rdi.toBitVec + s.regs.rbx.toBitVec * 4#64 - d.rs).toNat = 4 * (pD x.a + j) := by
    have hr16 : 4 * LD x.a d ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; lia
    rw [hdi, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, hr4, BitVec.toNat_ofNat]
    have := d.rs.isLt; have := d.g.sp.isLt
    lia
  have hacc2 : WrOK (s.regs.rdi.toBitVec + s.regs.rbx.toBitVec * 4#64) 4 := by
    have hr16 : 4 * LD x.a d ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; lia
    have hea : (s.regs.rdi.toBitVec + s.regs.rbx.toBitVec * 4#64).toNat = d.rs.toNat + 4 * (pD x.a + j) := by
      have h1 := hk2
      rw [BitVec.toNat_sub] at h1
      have := d.rs.isLt; have := (s.regs.rdi.toBitVec + s.regs.rbx.toBitVec * 4#64).isLt; lia
    refine harea.2.2.within ?_
    have := x.lo.isLt
    rw [BitVec.toNat_sub, hea]
    lia
  have hi4 : 4 * (d.g.cnP + j) / 4 = d.g.cnP + j := by lia
  have hi5 : 4 * (pD x.a + j) / 4 = pD x.a + j := by lia
  have hbx' : (s.regs.rbx.toBitVec + 1#64).toNat = j + 1 := by
    rw [BitVec.toNat_add, hbx]; simp only [BitVec.toNat_ofNat]; lia
  have hlen' : (cur.set (pD x.a + j) (d.g.mvs.getD (d.g.cnP + j) 0#32)).length = LD x.a d := by
    rw [List.length_set]; exact hlen
  have hcp' : ∀ i < pD x.a, (cur.set (pD x.a + j) (d.g.mvs.getD (d.g.cnP + j) 0#32))[i]? = x.a.vs[i]? := fun i hi => by
    rw [List.getElem?_set_ne (by lia)]; exact hcp i hi
  have hcq' : ∀ q < j + 1, (cur.set (pD x.a + j) (d.g.mvs.getD (d.g.cnP + j) 0#32))[pD x.a + q]? =
      d.g.mvs[d.g.cnP + q]? := fun q hq => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | hq
    · rw [List.getElem?_set_ne (by lia)]; exact hcq q hq
    · subst hq
      rw [List.getElem?_set_self (by lia), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by lia : d.g.cnP + q < d.g.mvs.length)]
      rfl
  xrun hk
  all_goals first
    | (have hne : (s.regs.rbx.toBitVec + 1#64 == s.regs.r13.toBitVec) = false := by assumption
       have hjn' : j + 1 < d.g.rl.nfields := by
         have : j + 1 ≠ d.g.rl.nfields := by
           intro he; apply absurd hne; simp only [beq_iff_eq, Bool.not_eq_false]
           apply BitVec.eq_of_toNat_eq; lia
         lia
       xcut (.vb d (cur.set (pD x.a + j) (d.g.mvs.getD (d.g.cnP + j) 0#32)) (j + 1))
       case pre =>
         exact ⟨⟨⟨hbp, h14, h15, hdf, hkept⟩, hsp, hr12, hr13, hT, hdg⟩, hlen', hjn', hbx', hsi, hdi, hcp', hcq'⟩
       case mem =>
         rw [hk2, hi5, hi4] at hm
         simp only [VMem, DMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, ConLecheX86.Prove.F7.IotaRec.Buf, DV.fr, LD, BufCells]
         rw [← hbp]
         xsep hm
       all_goals lia)
    | (have heq : s.regs.rbx.toBitVec + 1#64 = s.regs.r13.toBitVec := by assumption
       have hjN : j + 1 = d.g.rl.nfields := by have := congrArg BitVec.toNat heq; lia
       xcut (.go d (cur.set (pD x.a + j) (d.g.mvs.getD (d.g.cnP + j) 0#32)))
       case pre =>
         exact ⟨⟨⟨hbp, h14, h15, hdf, hkept⟩, hsp, hr12, hr13, hT, hdg⟩, hlen', hcp', fun k hk => hcq' k (by lia)⟩
       case mem =>
         rw [hk2, hi5, hi4] at hm
         simp only [VMem, DMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, ConLecheX86.Prove.F7.IotaRec.Buf, DV.fr, LD, BufCells]
         rw [← hbp]
         xsep hm
       all_goals lia)

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 8000000 in
theorem r_go {k : Nat} (hk : XInfixAt code k) (n nd : Nat) (hnd : nd ≤ 65536)
    (hirr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp)
    (ra : Int64) (t : MachineData) (d : DV (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (cur : List (BitVec 32)) :
    (cuts W K n x R ra t).Region (ConLecheX86.F2.Prove.F7.IotaRec.Post W K n x R ra t) (.go d cur) := by
  xenter hk
  obtain ⟨⟨⟨hbp, h14, h15, hdf, hkept⟩, hsp, hr12, hr13, hT, hdg⟩, hlen, hcp, hcq⟩ := hpre
  obtain ⟨hdg0, hrsL, hlimrs, hrs16⟩ := id hdg
  obtain ⟨_, _, ⟨⟨hS, hB, hregs, -, -, hφt, hslack, hneed⟩, -⟩, ⟨hacc, hbacc, harea⟩, hlimt⟩ := id hT
  obtain ⟨hfb, hmb, hmb2, hspmb, hlim, hsf, hal, hfr, hfe, hrun, hbody, hwb, hlb, hrep2, hgeo2, hext2, hext2c,
    hφ2, hext2c_pk⟩ := id hdg0
  obtain ⟨hrdi, hrsi, hrdx, hrcx, hr8, hr9, hbuf, hls, hmI, hcn, hdty, hrn, hisn, hfire⟩ := hregs
  obtain ⟨hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16⟩ := hfb
  obtain ⟨hCj, hrule, hfind, hmlen, hmvlen, hmvs, hlive, happ, hview, hargsacc, hext1, hmbfb⟩ := id hmb
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; lia)
  have hfw : WrOK s.regs.rbp.toBitVec 256 := by
    rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecD.frame_wr harea hfbn (by unfold cStackSlack at hslack; lia)
  have hvs32 : x.a.vs.length < 2 ^ 32 := hbuf.2.2.1
  have hpv : pD x.a ≤ x.a.vs.length := by unfold pD; lia
  have hLD : LD x.a d = pD x.a + d.g.rl.nfields := rfl
  have hlors : x.lo.toNat ≤ d.rs.toNat := by unfold cStackSlack at hslack; lia
  simp only [VMem, DMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, ConLecheX86.Prove.F7.IotaRec.Buf, DV.fr, LD, BufCells]
  rw [← hbp]
  have hnf32 : d.g.rl.nfields < 2 ^ 32 := by rw [← hrule.2.2.1]; exact Nat.mod_lt _ (by decide)
  have hcur : cur = x.a.vs.take (pD x.a) ++ d.g.mvs.drop d.g.cnP := by
    apply List.ext_getElem?
    intro q
    by_cases hq1 : q < pD x.a
    · rw [hcp q hq1, List.getElem?_append_left (by rw [List.length_take]; lia),
        List.getElem?_take_of_lt hq1]
    · by_cases hq2 : q < LD x.a d
      · have := hcq (q - pD x.a) (by lia)
        rw [show pD x.a + (q - pD x.a) = q by lia] at this
        rw [this, List.getElem?_append_right (by rw [List.length_take]; lia), List.getElem?_drop,
          List.length_take, Nat.min_eq_left hpv]
      · rw [List.getElem?_eq_none (by lia), List.getElem?_eq_none]
        simp only [List.length_append, List.length_take, List.length_drop]
        lia
  xrun hk
  have hb32 : d.body < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hlb
  have htop : d.rs + BitVec.ofNat 64 (4 * (pD x.a + d.g.rl.nfields)) - BitVec.ofNat 64 (4 * cur.length) = d.rs := by
    rw [hlen, hLD]; exact BitVec.add_sub_cancel _ _
  have hr16 : 4 * LD x.a d ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; lia
  have htopN : (d.rs + BitVec.ofNat 64 (4 * (pD x.a + d.g.rl.nfields))).toNat = d.rs.toNat + 4 * LD x.a d := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : 4 * (pD x.a + d.g.rl.nfields) < 2 ^ 64)]
    have := d.g.sp.isLt
    lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h1 := harea.below (n := t.regs.rsp.toBitVec.toNat - d.rs.toNat + 8) (by unfold cStackSlack at hslack; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (t.regs.rsp.toBitVec.toNat - d.rs.toNat + 8) =
      s.regs.rsp.toBitVec - 8#64 by
        rw [hsp]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := d.rs.isLt; unfold cStackSlack at hslack
        lia] at h1
  xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le (ConLecheX86.F2.Prove.F7.KView.withEnv W) hirr (Nat.le_refl _)) with
    (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x d.x2 d.σ2 d.φ2
      (⟨d.body, d.rs + BitVec.ofNat 64 (4 * (pD x.a + d.g.rl.nfields)), cur, 0⟩ : RangeA)) (frame := F1)
  case F1 =>
    exact ConLecheX86.Prove.Store.pointsToWords32 x.a.buf x.a.vs ∗ ((memRegion (d.rs + BitVec.ofNat 64 (4 * (pD x.a + d.g.rl.nfields)))
        (ConLecheX86.Prove.F7.IotaRec.rnd16 (pD x.a + d.g.rl.nfields) - 4 * (pD x.a + d.g.rl.nfields)) ∗
      memRegion d.g.sp (d.g.mb.toNat - d.g.sp.toNat) ∗ ConLecheX86.Prove.Store.pointsToWords32 d.g.mb d.g.mvs ∗
        memRegion (d.g.mb + BitVec.ofNat 64 (4 * d.g.mvs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 d.g.mvs.length - 4 * d.g.mvs.length)) ∗
      (s.regs.rbp.toBitVec ↦₆₄* d.g.fr.set 23 d.w) ∗ Push4 ra t s.regs.rbp.toBitVec ∗ R)
  case hmem =>
    simp only [KAt, RangeA.xcells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [htop, hsp]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ConLecheX86.Prove.F7.IotaRecD.liveE_dec hrep2.1.wf hlb, fun v hv => ?_⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 ((d.g.fr.set 23 d.w).getD 23 0#64))).toNat = d.body
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hfr]; decide), Option.getD_some]
      simp only [BitVec.toNat_setWidth]
      rw [hwb, Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt (by lia)]
    · show s.regs.rsp.toBitVec + (s.regs.r12.toBitVec + s.regs.r13.toBitVec) * 4#64 =
        d.rs + BitVec.ofNat 64 (4 * (pD x.a + d.g.rl.nfields))
      rw [hsp]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_add, hr12, hr13]
      simp only [BitVec.toNat_ofNat]
      lia
    · show (s.regs.r12.toBitVec + s.regs.r13.toBitVec).toNat = cur.length
      rw [BitVec.toNat_add, hr12, hr13, hlen, hLD]
      lia
    · rfl
    · show 4 * cur.length ≤ (d.rs + BitVec.ofNat 64 (4 * (pD x.a + d.g.rl.nfields))).toNat
      rw [htopN]; lia
    · rw [hcur] at hv
      rcases List.mem_append.mp hv with hv | hv
      · exact ConLecheX86.Prove.F7.IotaRecD.liveE_dec hrep2.1.wf (LiveE.ext hext2 (hbuf.2.2.2 v (List.mem_of_mem_take hv)))
      · have hm : v.toNat ∈ d.g.margs := by
          rw [← hmvs]; exact List.mem_map_of_mem (List.mem_of_mem_drop hv)
        exact ConLecheX86.Prove.F7.IotaRecD.liveE_dec hrep2.1.wf (LiveE.ext hext2c (LiveE.ext hext1 (hmb2 _ hm)))
  case hrep => exact hrep2
  case hn => exact Nat.le_trans hφ2 hφt
  case htop => exact Nat.le_trans hφ2 hφt
  case hlo => exact hslack
  case hneed =>
    show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
    rw [hsp]; unfold cStackSlack at hslack; lia
  case hacc => exact hacc.of_geom hgeo2
  case hxacc =>
    show RdOK (d.rs + BitVec.ofNat 64 (4 * (pD x.a + d.g.rl.nfields)) - BitVec.ofNat 64 (4 * cur.length))
      (4 * cur.length)
    rw [htop]
    refine RdOK.within_wr harea.2.2 ?_
    have := x.lo.isLt
    rw [BitVec.toNat_sub]
    unfold cStackSlack at hslack
    lia
  case harea => exact harea'
  case hal => rw [hsp]; exact hrs16
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
    exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb (any_absorb (any_absorb (any_absorb hm'))))
  case hret =>
    intro s1 v1 σ3 x3 φ3 hm1 hres1 hrep3 hgeo3 hext3 hφ3 hext3_pk
    have hv32 : (v1 : Nat) < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hres1.2
    have hwv : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1 := by
      have h0 : s1.regs.rax.toBitVec.toNat = v1 := hres1.1
      simp only [BitVec.toNat_setWidth]
      rw [h0, Nat.mod_eq_of_lt hv32, Nat.mod_eq_of_lt (Nat.lt_trans hv32 (by decide))]
    have hm1' : Red.instRevRangeF2 d.body
        ((x.a.vs.take (min x.a.rP (x.a.mI + 1)) ++ d.g.mvs.drop d.g.cnP).map BitVec.toNat).toArray 0
        (x.a.vs.take (min x.a.rP (x.a.mI + 1)) ++ d.g.mvs.drop d.g.cnP).length 0 d.σ2 = .ok (v1, σ3) := by
      have h := hm1
      rw [hcur] at h
      exact h
    have hmod : theRun W K n x x.σ = .ok (some v1, σ3) := by
      rw [hrun]; unfold RD
      rw [← hmvs]
      exact restD_run hbody hm1'
    have hBm : ((ConLecheX86.Prove.Store.pointsToWords32 d.rs cur ∗
          memRegion (d.rs + BitVec.ofNat 64 (4 * (pD x.a + d.g.rl.nfields)))
            (ConLecheX86.Prove.F7.IotaRec.rnd16 (pD x.a + d.g.rl.nfields) - 4 * (pD x.a + d.g.rl.nfields))) ∗
        memRegion d.g.sp (d.g.mb.toNat - d.g.sp.toNat) ∗
          (ConLecheX86.Prove.Store.pointsToWords32 d.g.mb d.g.mvs ∗
            memRegion (d.g.mb + BitVec.ofNat 64 (4 * d.g.mvs.length))
              (ConLecheX86.Prove.F7.IotaRec.rnd16 d.g.mvs.length - 4 * d.g.mvs.length))) ⊢
        memRegion d.rs ((fb t).toNat - d.rs.toNat) := by
      have hr16m : 4 * d.g.mvs.length ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 d.g.mvs.length := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; lia
      have e1 : (fb t).toNat - d.rs.toNat = ConLecheX86.Prove.F7.IotaRec.rnd16 (pD x.a + d.g.rl.nfields) +
          ((d.g.mb.toNat - d.g.sp.toNat) + ConLecheX86.Prove.F7.IotaRec.rnd16 d.g.mvs.length) := by rw [← hLD]; lia
      have c1 : d.rs + BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (pD x.a + d.g.rl.nfields)) = d.g.sp := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, ← hLD]
        have := d.g.sp.isLt
        rw [Nat.mod_eq_of_lt (by lia : ConLecheX86.Prove.F7.IotaRec.rnd16 (LD x.a d) < 2 ^ 64)]
        lia
      have c2 : d.g.sp + BitVec.ofNat 64 (d.g.mb.toNat - d.g.sp.toNat) = d.g.mb := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have := d.g.mb.isLt
        rw [Nat.mod_eq_of_lt (by lia : d.g.mb.toNat - d.g.sp.toNat < 2 ^ 64)]
        lia
      have hb1 := buf_region d.rs cur (by rw [hlen]; have := (fb t).isLt; lia)
      rw [hlen, hLD] at hb1
      have hb2 := buf_region d.g.mb d.g.mvs (by have := (fb t).isLt; lia)
      have := (fb t).isLt
      rw [e1, ConLecheX86.Prove.F7.IotaRecD.region_cat c1 (by lia), ConLecheX86.Prove.F7.IotaRecD.region_cat c2 (by lia)]
      exact sepConj_mono hb1 (sepConj_mono (SepProp.entails_refl _) hb2)
    xrun hk
    xcut (.ret (some v1) σ3 x3 φ3 d.fr d.rs
      ((ConLecheX86.Prove.Store.pointsToWords32 d.rs cur ∗
          memRegion (d.rs + BitVec.ofNat 64 (4 * (pD x.a + d.g.rl.nfields)))
            (ConLecheX86.Prove.F7.IotaRec.rnd16 (pD x.a + d.g.rl.nfields) - 4 * (pD x.a + d.g.rl.nfields))) ∗
        memRegion d.g.sp (d.g.mb.toNat - d.g.sp.toNat) ∗
          (ConLecheX86.Prove.Store.pointsToWords32 d.g.mb d.g.mvs ∗
            memRegion (d.g.mb + BitVec.ofNat 64 (4 * d.g.mvs.length))
              (ConLecheX86.Prove.F7.IotaRec.rnd16 d.g.mvs.length - 4 * d.g.mvs.length))))
    case pre =>
      refine ⟨⟨hbp, h14, h15, rfl, hkept⟩, hsp, hT, hlors, by lia, by simp only [DV.fr, List.length_set]; exact hfr,
        hBm, ⟨hwv, hres1.2⟩, hmod, hrep3, hgeo2.trans hgeo3, hext2.trans hext3, Nat.le_trans hφ3 hφ2,
        ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2c_pk hext3_pk⟩
    case mem =>
      simp only [KAt, RangeA.xcells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell] at hm
      rw [htop, hsp] at hm
      simp only [DMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, BufCells, DV.fr]
      rw [← hbp]
      xsep hm
    all_goals lia

/-- Every region of D's cut table. -/
theorem regions {k : Nat} (hk : XInfixAt code k) (n nd : Nat) (hnd : nd ≤ 65536)
    (hrba : (ruleBodyAtK W nd).Meets 0 (Kraken.Labels.label! "rule_body_at"))
    (hirr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData) :
    ∀ i, (cuts W K n x R ra t).Region (ConLecheX86.F2.Prove.F7.IotaRec.Post W K n x R ra t) i
  | .ok g => r_ok W K hk n nd hnd hrba x R ra t g
  | .none g => r_none W K hk n x R ra t g
  | .pm d => r_pm W K hk n x R ra t d
  | .va d cur i => r_va W K hk n x R ra t d cur i
  | .vm d cur => r_vm W K hk n x R ra t d cur
  | .vb d cur j => r_vb W K hk n x R ra t d cur j
  | .go d cur => r_go W K hk n nd hnd hirr x R ra t d cur
  | .ret v σ' x' φ' fr sp Bm => r_ret W K hk n x R ra t v σ' x' φ' fr sp Bm

/-- **Region D from CD** (`iota_rec__ok`): every run reaches the contract's outcome. -/
theorem runs_ok {k : Nat} (hk : XInfixAt code k) (n nd : Nat) (hnd : nd ≤ 65536)
    (hrba : (ruleBodyAtK W nd).Meets 0 (Kraken.Labels.label! "rule_body_at"))
    (hirr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData) :
    ∀ g s, XD W K n x R ra t g s →
      Runs (Kraken.Labels.label! "iota_rec__ok") s (ConLecheX86.F2.Prove.F7.IotaRec.Post W K n x R ra t) := by
  intro g s ⟨hin, hfb, hmb, hmb2, _, hspmb, hlim, hrun, hm⟩
  exact (cuts W K n x R ra t).runs_label (regions W K hk n nd hnd hrba hirr x R ra t) (.ok g) rfl
    ⟨hin, hfb, hmb, hmb2, hspmb, hlim, hrun⟩ hm

/-- **Region D from none** (`iota_rec__none`): every run reaches the contract's outcome. -/
theorem runs_none {k : Nat} (hk : XInfixAt code k) (n nd : Nat) (hnd : nd ≤ 65536)
    (hrba : (ruleBodyAtK W nd).Meets 0 (Kraken.Labels.label! "rule_body_at"))
    (hirr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData) :
    ∀ g s, XN W K n x R ra t g s →
      Runs (Kraken.Labels.label! "iota_rec__none") s (ConLecheX86.F2.Prove.F7.IotaRec.Post W K n x R ra t) := by
  intro g s ⟨hin, hrun, hm⟩
  exact (cuts W K n x R ra t).runs_label (regions W K hk n nd hnd hrba hirr x R ra t) (.none g) rfl
    ⟨hin, hrun⟩ hm

end Region

end ConLecheX86.F2.Prove.F7.IotaRecD
