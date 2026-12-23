import ConLecheX86Text.Version14
import ConLecheX86.Prove.F7.M2c.CtorView
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.M2c.Code
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Prove.F7.ReduceNatBase
import ConLecheX86Text.F2
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.F2.Prove.F7.M2c.CtorView

open ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.M2c.Code
open ConLecheX86.Prove.F7.M2c.CtorView (run_head run_find run_ctor wpS_rd rd_fld0 rdok_fld0 zx_ofNat32
  ofNat_eq_lit ofNat_ne_lit end_any any_here any_skip any_last any_chain)

/-! ## Reads of units -/

section Reads

theorem rd_hdr8 {P F : SepProp} {a r : BitVec 64} {us : List (BitVec 32)} {j : Nat}
    (h : P ⊢ (X86WP.Heap.pointsToWords32 a us) ∗ F) (hr : r = a + BitVec.ofNat 64 (4 * j)) (hj : j < us.length) :
    MemRd (Satisfies P) r .W8 (BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8)) := by
  rw [X86WP.Heap.WordList.words32_cell a us j hj, sepConj_assoc] at h
  have hm := MemRd.of_pts32_low (w := .W8) h (by decide)
  have e : (us.getD j 0#32).setWidth Width.W8.bits =
      BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8) := by
    show (us.getD j 0#32).setWidth 8 = _
    apply BitVec.eq_of_toNat_eq
    have ht := ConLecheX86.Prove.Store.tag32u us j
    simp only [BitVec.toNat_setWidth] at ht
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hr]
  rw [e] at hm
  exact hm

/-- The unit `j + q` of a unit list at `a`, the node at unit `j` being at `r`, read at byte `4q` past `r`. -/
theorem rd_unit {P F : SepProp} {a r : BitVec 64} {us : List (BitVec 32)} {j q c : Nat}
    (h : P ⊢ (X86WP.Heap.pointsToWords32 a us) ∗ F) (hr : r = a + BitVec.ofNat 64 (4 * j)) (hc : c = 4 * q) (hj : j + q < us.length)
    (hN : 4 * us.length ≤ 2 ^ 64) :
    MemRd (Satisfies P) (r + BitVec.ofNat 64 c) .W32 (us.getD (j + q) 0#32) := by
  have hk : (r + BitVec.ofNat 64 c - a).toNat = 4 * (j + q) := by
    subst hr; subst hc
    rw [show a + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 (4 * q) - a =
      BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 (4 * q) by bv_omega]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hm := X86WP.Heap.MemRd.of_words32_in h hk (by omega) (by omega)
  rwa [show 4 * (j + q) / 4 = j + q by omega] at hm

theorem rdok_unit [XHost] {a r : BitVec 64} {N j c n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (4 * j))
    (hb : 4 * j + c + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK (r + BitVec.ofNat 64 c) n := by
  refine RdOK.within_wr hw ?_
  have e : r + BitVec.ofNat 64 c - a = BitVec.ofNat 64 (4 * j + c) := by
    rw [hr, BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_ofNat]
  have := Nat.mod_le (4 * j + c) (2 ^ 64)
  omega

theorem rdok_unit0 [XHost] {a r : BitVec 64} {N j n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (4 * j))
    (hb : 4 * j + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK r n := by
  have := rdok_unit (c := 0) hw hr (by omega) hN
  simpa using this

/-- The address of unit `j` at a scaled index `idx * 4` (`idx.toNat = j`). -/
theorem ix4_addr0 (a idx : BitVec 64) {j : Nat} (hj : idx.toNat = j) :
    a + idx * 4#64 = a + BitVec.ofNat 64 (4 * j) := by
  rw [X86WP.Heap.WordList.ix4_addr0, hj]

/-- The base of a CREC's word list is above 0. -/
theorem crec_base_pos {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {R base : BitVec 64}
    (hc : CRecAt e c R base) (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) : 0 < base.toNat := by
  obtain ⟨o, ⟨-, hb, -⟩ | ⟨-, hb, -⟩⟩ := hc <;> subst hb
  · exact hr.eb_geom.1
  · exact hr.rb_geom.1

/-- Where a CREC lies: in ENV or in the overlay's record area. -/
theorem crec_split [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {R base : BitVec 64}
    (hc : CRecAt e c R base) (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (ha : EnvAcc e) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat), R = base + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ WrOK base (8 * ws.length) ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      ∀ S, EnvCells S e ⊢ (base ↦₆₄* ws) ∗ anyHeap := by
  obtain ⟨o, ⟨hR, hb, hok⟩ | ⟨hR, hb, hok⟩⟩ := hc
  · subst hb
    refine ⟨e.ews, e.et, o, hR, hok, hr.et_le, ha.1, hr.eb_geom.2, fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact any_here | exact any_last | apply any_skip)
  · subst hb
    refine ⟨e.rws, e.rt, o, hR, hok, hr.rt_le, ha.2.2.2, (Nat.le_of_lt hr.rb_geom.2), fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact any_here | exact any_last | apply any_skip)

/-- The environment's cells inside the knot's cells. -/
theorem kcells_env [XHost] (W : ConLecheX86.F2.Prove.F7.KView) {S B : BitVec 64}
    {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {P F A : SepProp}
    (hP : P ⊢ KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x ∗ F) (hE : EnvCells S x.env ⊢ A ∗ anyHeap) :
    P ⊢ A ∗ anyHeap := by
  have h0 : KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x ⊢ EnvCells S x.env ∗ anyHeap := by
    show StoreCells2 B S x.img ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells S x.tv ∗ EnvCells S x.env ∗ _ ∗ _ ⊢ _
    exact any_skip (any_skip any_here)
  exact any_chain (any_chain (SepProp.entails_trans hP any_here) h0) hE

/-- The arena's units inside the knot's cells. -/
theorem kcells_arena (V : ConLecheX86.F2.Prove.F7.KView) {S B : BitVec 64} {x : KImg V} {P F : SepProp}
    (hP : P ⊢ KCells V S B x ∗ F) : P ⊢ (X86WP.Heap.pointsToWords32 B x.img.us) ∗ anyHeap := by
  have h0 : KCells V S B x ⊢ (X86WP.Heap.pointsToWords32 B x.img.us) ∗ anyHeap := by
    show ((X86WP.Heap.pointsToWords32 B x.img.us) ∗ _) ∗ _ ⊢ _
    rw [sepConj_assoc]
    exact any_here
  exact any_chain (SepProp.entails_trans hP any_here) h0

end Reads

/-! ## Facts of the store (the header unit, the name unit) -/

section Store

/-- A constant node: its name is a NAME node below `2^32`, and the unit `h + 2` is the name. -/
theorem viewE_const {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h cj usj : Handle}
    (hv : st.viewE? h = some (.const cj usj)) :
    (∃ v, st.node? cj = some (.n v)) ∧ cj < 2 ^ 32 ∧ img.us.getD (h + 2) 0 = BitVec.ofNat 32 cj := by
  have hwf := hok.wf2.toWF
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hd
  have hn : (st.decodeN cj).isSome := by
    cases h1 : st.decodeN cj <;> cases h2 : st.decodeLs usj <;> simp_all [opt2]
  obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.mp hn
  have hinv := ConLecheX86.Link.decodeN_inv hnm
  have hw : ∃ w, st.viewN? cj = some w := by
    cases nm with
    | anonymous => exact ⟨_, hinv⟩
    | str _ _ => obtain ⟨_, _, hv, -⟩ := hinv; exact ⟨_, hv⟩
    | num _ _ => obtain ⟨_, hv, -⟩ := hinv; exact ⟨_, hv⟩
  obtain ⟨w, hw⟩ := hw
  have hnode := ConLecheX86.Link.node?_of_viewN hw
  have hc32 := (handle_bounds hwf hnode).2
  have hu32 : usj < 2 ^ 32 := by
    obtain ⟨-, l, hl⟩ := ConLecheX86.Prove.F7.ReduceNat.const_kids hwf hv
    exact (handle_bounds hwf (ConLecheX86.Link.node?_of_viewLs hl)).2
  refine ⟨⟨w, hnode⟩, hc32, ?_⟩
  obtain ⟨ent, he, hne⟩ := viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hne] at hf
  exact (u64At_pack (show u64At img.us (h + 2) = pack cj usj from hf) hc32 hu32).1

/-- The tag byte of a live expression node, as the field the read gives (the header unit). -/
theorem tag_fld {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : ConLecheX86.Prove.Store.fld (hdrAt img.us h) 0 8 = tagOf (.e v) := by
  obtain ⟨ent, he, hn⟩ := viewE_entry hv
  have := (hok.arena.node h ent he).1.tag
  rw [hn] at this
  exact this

/-- A tag byte other than `E_CONST` (4): not a constant. -/
theorem not_const_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (ht : (BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (hdrAt img.us h) 0 8) == 4#8) = false) :
    ∀ c u, v ≠ .const c u := by
  intro c u hc
  subst hc
  rw [tag_fld hok hv] at ht
  simp [tagOf] at ht

/-- The tag byte `E_CONST` (4): a constant. -/
theorem const_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (ht : BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (hdrAt img.us h) 0 8) = 4#8) :
    ∃ c u, v = .const c u := by
  have h4 := ofNat_eq_lit ht (ConLecheX86.Prove.F7.M2c.CtorView.fld_lt _ _ _) (by decide)
  rw [tag_fld hok hv] at h4
  cases v <;> simp [tagOf] at h4 ⊢

end Store

section Region

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView)

/-- `ctorViewK`'s outcomes are those of `rmC` (`rmCX.outcome_eq`). -/
abbrev cvR (nd : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CVA) :=
  rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := CVA.regs, res := MajorRes, need := nd }
    (fun x fe _ => withEn x.en (ctorViewH fe x.e)) fuelTop

theorem out_eq (nd : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CVA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (ctorViewK W nd).Outcome 0 x R ra t = (cvR W nd).Outcome 0 x R ra t := rfl

inductive Cut | entry

def cuts (nd : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CVA) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts Cut where
  lab | .entry => "ctor_view"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctorViewK W nd).args x s ∧ (ctorViewK W nd).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗
          ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗ ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 0

/-- **The return through the frame** of one pushed word (given back to the stack area). -/
theorem cv_ret {nd : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CVA} {R : SepProp} {ra : Int64}
    {t s st : MachineData}
    (v : MajorViewH × EnvImg) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat)
    {w1 : BitVec 64}
    (hsp : s.regs.rsp = t.regs.rsp) (h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : withEn x.a.en (ctorViewH x.fe x.a.e) x.σ = .ok (v, σ') ∧ MajorRes v σ' st.noMem ∧
      KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x' σ' ∧
      KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗
        (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗ (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ w1) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (cvR W nd).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) (sig := { regs := CVA.regs, res := MajorRes, need := nd })
    (m := fun x fe _ => withEn x.en (ctorViewH fe x.e)) (n := fuelTop) v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved
    hkept hres ?_
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [← hsp, memRegion_split_below (n := 8) h8]
  rw [hr8] at hm
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))) hm
  simp only [ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
      ConLecheX86.Prove.F7.TowerCell, emp_sepConj]
  xsep hm'

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code_ctor_view k) (nd : Nat) (hnd : 16 ≤ nd)
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hf : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CVA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W nd x R ra t).Region ((ctorViewK W nd).Outcome 0 x R ra t) .entry := by
  rw [out_eq]
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, ⟨hdi, hlive⟩, hrep, hφn, hφt, hlim, hneed⟩, hxi⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hneed' : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h16 : x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hok := hrep.1
  have he32 : x.a.e < 2 ^ 32 := LiveE.lt32 hok.wf2 hlive
  rw [memRegion_split_below (n := 8) (by omega)]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 8) (by omega)
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have := harea.below (n := 16) h16
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by bv_omega] at this
  have hal' : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by omega
  xrun hk
  refine wpS_callSpineLen (ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?F1) (by xtgt) hsl x x.x x.σ x.φ emp
    x.a.e ?hmem1 ?h14a ?h15a ?hrdi1 hlive hrep hacc ?harea1 ?hlo1 ?hal1 ?hdf1 ?hret1
  case hmem1 =>
    simp only [KAt, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
      ConLecheX86.Prove.F7.TowerCell]
    rw [hr8]
    xent
  case h14a => exact h14
  case h15a => exact h15
  case hrdi1 => exact hdi
  case harea1 => exact harea'
  case hlo1 => show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega
  case hal1 => exact hal'
  case hdf1 => exact hdf
  case hret1 =>
    rintro s1 ⟨na, hh, hna, hfn, hrax1, hrdx1, hhl⟩
    simp only [KAt, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
      ConLecheX86.Prove.F7.TowerCell, emp_sepConj]
    have hdx1 : s1.regs.rdx.toBitVec.toNat = hh := hrdx1
    obtain ⟨hv, hvh⟩ := Option.isSome_iff_exists.mp hhl
    have hspan : (hh : Nat) + 3 ≤ x.x.img.us.length := viewE_span hok hvh
    have hB : WrOK x.B (4 * x.x.img.us.length) := hacc.1.2.1
    have hcap : 4 * x.x.img.us.length ≤ 2 ^ 64 := by
      have h1 := hok.arena.len
      have h2 := hok.wf2.cap_le
      omega
    have ha0 : s.regs.r15.toBitVec + s1.regs.rdx.toBitVec * 4#64 = x.B + BitVec.ofNat 64 (4 * hh) := by
      rw [h15]; exact ix4_addr0 _ _ hdx1
    have hrd0 : RdOK (s.regs.r15.toBitVec + s1.regs.rdx.toBitVec * 4#64) 1 :=
      rdok_unit0 hB ha0 (by omega) hcap
    refine wpS_rd (rd_hdr8 (kcells_arena _ (x := x.x) (S := x.S) (B := x.B) (by xent)) ha0 (by omega))
      (fun hr0 => ?_)
    xrun hk
    rotate_left
    ·
      rename_i htag _
      xend
      have hn := not_const_of_tag hok hvh htag
      refine cv_ret W (.stuck x.a.e, x.a.en) x.σ x.x x.φ hsp (by omega) rfl (by first | rfl | exact hdf) hsaved
        hkept ⟨withEn_ok.mpr ⟨run_head hfn hvh hn, rfl⟩, ⟨zx32 hdi he32, hlive, rfl⟩, hrep, KGeom.refl _,
          Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ hm
    rename_i htag
    obtain ⟨cj, usj, rfl⟩ := const_of_tag hok hvh htag
    obtain ⟨hcjN, hcj32, hcju⟩ := viewE_const hok hvh
    have hrd1 : RdOK (s.regs.r15.toBitVec + s1.regs.rdx.toBitVec * 4#64 + BitVec.ofNat 64 8) 4 :=
      rdok_unit hB ha0 (by omega) hcap
    refine wpS_rd (rd_unit (q := 2) (c := 8)
      (kcells_arena _ (x := x.x) (S := x.S) (B := x.B) (by xent)) ha0 rfl (by omega) hcap)
      (fun hr1 => ?_)
    xrun hk
    have hφ64 : x.φ < 2 ^ 64 := by unfold fuelTop at hφt; omega
    refine wpS_callEnvFind W (F := ?F2) (by xtgt) hf x x.x x.σ x.φ emp cj ?hmem2 ?h14b ?h15b ?hrdi2 hcjN
      hrep hφ64 hacc ?harea2 ?hlo2 ?hal2 ?hdf2 ?hret2 ?hend2
    case hmem2 =>
      simp only [KAt, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
      ConLecheX86.Prove.F7.TowerCell]
      xent
    case h14b => exact h14
    case h15b => exact h15
    case hrdi2 => exact unit_val hcju hcj32
    case harea2 => exact harea'
    case hlo2 => show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega
    case hal2 => exact hal'
    case hdf2 => first | rfl | exact hdf
    case hend2 =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (end_any hm' (by xent))))
    case hret2 =>
      intro s2 φ2 hφ2 hans2 hdi2 h92 h102 h112
      simp only [KAt, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
      ConLecheX86.Prove.F7.TowerCell, emp_sepConj]
      unfold FindAns at hans2
      cases hf2 : x.fe.findV x.σ.store cj with
      | none =>
        simp only [hf2] at hans2
        have hrax2 : s2.regs.rax.toBitVec = 0#64 := hans2.1
        xrun hk
        all_goals try (have hz : (s2.regs.rax.toBitVec == 0#64) = false := by assumption
                       rw [hrax2] at hz
                       exact absurd hz (by decide))
        ·
          xend
          have hn : ∀ cvj nP nF ind, x.fe.findV x.σ.store cj ≠ some (.ctorInfo cvj nP nF ind) := by
            intro cvj nP nF ind h; rw [hf2] at h; cases h
          refine cv_ret W (.stuck x.a.e, x.a.en) x.σ x.x φ2 hsp (by omega) rfl (by first | rfl | exact hdf) hsaved
            hkept ⟨withEn_ok.mpr ⟨run_find hfn hvh hn, rfl⟩, ⟨zx32 hdi he32, hlive, rfl⟩, hrep, KGeom.refl _,
              Store.Ext.refl _, hφ2, fun _ _ _ => rfl⟩ hm
      | some c =>
        simp only [hf2] at hans2
        have hans2' : CRecAt x.x.env c s2.regs.rax.toBitVec s2.regs.rdx.toBitVec := hans2
        have hne2 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep.2.2.1.1 hans2'
        xrun hk
        all_goals try (have hz : s2.regs.rax.toBitVec = 0#64 := by assumption
                       exact absurd hz hne2)
        obtain ⟨ws1, lim1, o1, hR1, hc1, hlim1, hw1, hg1, hE1⟩ := crec_split hans2' hrep.2.2.1.1 hacc.2.2.1
        have hpos1 := crec_base_pos hans2' hrep.2.2.1.1
        have hb1 := hc1.1
        have ha4 : RdOK s2.regs.rax.toBitVec 1 := rdok_fld0 hw1 hR1 (by omega) (by omega)
        refine wpS_rd (rd_fld0 (w := .W8) (kcells_env W (x := x.x) (S := x.S) (B := x.B) (by xent) (hE1 _)) hR1
          (by omega) (by decide)) (fun hr4 => ?_)
        xrun hk
        ·
          have hk5 : kindOf ws1 o1 = 5 := by
            unfold kindOf
            exact ofNat_eq_lit (n := 8) (by assumption) (ConLecheX86.Prove.F7.M2c.CtorView.fld_lt _ _ _) (by decide)
          obtain ⟨cvj, nP, nF, ind, rfl⟩ := ckOf_eq_ctor.mp (hc1.kind.symm.trans hk5)
          xend
          refine cv_ret W (.ctor x.a.e cj usj cvj nP nF ind, x.a.en) x.σ x.x φ2 hsp (by omega) rfl
            (by first | rfl | exact hdf) hsaved hkept
            ⟨withEn_ok.mpr ⟨run_ctor hfn hvh hf2, rfl⟩,
              ⟨zx32 hdi he32, hlive, (by rw [show x.a.en = x.x.env from hxi]; exact hans2'), ⟨hh, hfn, hvh⟩,
                hrep.2.2.1.names.find hf2, (hrep.2.2.1.lives.find hf2).2.1⟩,
              hrep, KGeom.refl _,
              Store.Ext.refl _, hφ2, fun _ _ _ => rfl⟩ hm
        ·
          have hne5 : kindOf ws1 o1 ≠ 5 := by
            unfold kindOf
            exact ofNat_ne_lit (n := 8) (by assumption) (ConLecheX86.Prove.F7.M2c.CtorView.fld_lt _ _ _) (by decide)
          have hn : ∀ cvj nP nF ind, x.fe.findV x.σ.store cj ≠ some (.ctorInfo cvj nP nF ind) := by
            intro cvj nP nF ind h
            rw [hf2] at h
            cases h
            exact hne5 hc1.kind
          xend
          refine cv_ret W (.stuck x.a.e, x.a.en) x.σ x.x φ2 hsp (by omega) rfl
            (by first | rfl | exact hdf) hsaved hkept
            ⟨withEn_ok.mpr ⟨run_find hfn hvh hn, rfl⟩, ⟨zx32 hdi he32, hlive, rfl⟩, hrep, KGeom.refl _,
              Store.Ext.refl _, hφ2, fun _ _ _ => rfl⟩ hm

end Region

/-! ## The function meets its contract -/

section Meets

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView)

theorem ctorView_meets_code {k : Nat} (hk : XInfixAt code_ctor_view k) (nd : Nat) (hnd : 16 ≤ nd)
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hf : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (ctorViewK W nd).Meets 0 (Kraken.Labels.label! "ctor_view") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [ctorViewK, rmCX, rmC, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
      ConLecheX86.Prove.F7.TowerCell, BitVec.ofNat_eq_ofNat,
    BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact (cuts W nd x R ra t).runs_label (fun | .entry => r_entry W hk nd hnd hsl hf x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ctor_view_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.major_to_ctor k) (nd : Nat)
    (hnd : 16 ≤ nd)
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hf : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (ctorViewK W nd).Meets 0 (Kraken.Labels.label! "ctor_view") :=
  ctorView_meets_code W (X86WP.infix_append_left (code_eq_text ▸ hk)) nd hnd hsl hf

end Meets

end ConLecheX86.F2.Prove.F7.M2c.CtorView
