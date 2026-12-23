import ConLecheX86.F2.Prove.F7.StepBase2
import ConLecheX86.F2.Prove.F7.StepHead2
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Step
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop (UnfoldM stepUC uwlC HDL limW resUW costUW wpS_callKJ)

noncomputable section

section Regions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : UnfoldM)

omit [XHost] in
theorem hb_bv {v : BitVec 64} {n : Nat} (h : v.toNat = n) : v = BitVec.ofNat 64 n := by
  rw [← h]; simp

omit [XHost] in
theorem hb_nonconst_of_tag {v : NodeE} (h : tagOf (.e v) ≠ 4) : ∀ nm us, v ≠ .const nm us := by
  intro nm us he; subst he; simp [tagOf] at h

omit [XHost] in
theorem hb_const_of_tag {v : NodeE} (h : tagOf (.e v) = 4) : ∃ nm us : Nat, v = .const nm us := by
  cases v <;> simp_all [tagOf]

omit [XHost] in
theorem hb_viewE_const2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h n us : Nat}
    (hv : st.viewE? h = some (.const n us)) :
    (∃ v, st.node? n = some (.n v)) ∧ (∃ l, st.viewLs? us = some l) ∧ n < 2 ^ 32 ∧ us < 2 ^ 32 ∧
      u64At img.us (h + 2) = pack n us := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
  rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hd
  simp only at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨nm, ls, hn, hls, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  have hnn : ∃ v, st.viewN? n = some v := by
    rw [Store.decodeN] at hn
    cases hvn : st.viewN? n with
    | none => rw [hvn] at hn; cases hn
    | some v => exact ⟨v, rfl⟩
  have hll : ∃ l, st.viewLs? us = some l := by
    rw [Store.decodeLs] at hls
    cases hvl : st.viewLs? us with
    | none => rw [hvl] at hls; cases hls
    | some l => exact ⟨l, rfl⟩
  obtain ⟨vn, hvn⟩ := hnn
  obtain ⟨l, hvl⟩ := hll
  have hnd : st.node? n = some (.n vn) := ConLecheX86.Link.node?_of_viewN hvn
  have hld : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hvl
  have hn32 : n < 2 ^ 32 := (ConLecheX86.Prove.Store.handle_bounds hok.wf hnd).2
  have hus32 : us < 2 ^ 32 := (ConLecheX86.Prove.Store.handle_bounds hok.wf hld).2
  refine ⟨⟨vn, hnd⟩, ⟨l, hvl⟩, hn32, hus32, ?_⟩
  obtain ⟨ent, he, hnd⟩ := ConLecheX86.Prove.F7.viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hnd] at hf
  exact hf

omit [XHost] in
/-- The two units of a packed pair: `u64At us j = pack n m` gives unit `j` = `n` and unit `j + 1` = `m`. -/
theorem hb_pack_units {us : List (BitVec 32)} {j n m : Nat} (h : u64At us j = pack n m) (hn : n < 2 ^ 32)
    (hm : m < 2 ^ 32) : us.getD j 0#32 = BitVec.ofNat 32 n ∧ us.getD (j + 1) 0#32 = BitVec.ofNat 32 m := by
  have h1 := fld_u64At_loU us j
  have h2 := fld_u64At_hiU us j
  rw [h] at h1 h2
  simp only [ConLecheX86.Prove.Store.fld, pack, BitVec.toNat_ofNat] at h1 h2
  constructor
  · apply BitVec.eq_of_toNat_eq
    show (us.getD j 0).toNat = _
    rw [← h1, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    show (us.getD (j + 1) 0).toNat = _
    rw [← h2, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem hb_viewLs_len2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat}
    {l : List Handle} (hv : st.viewLs? us = some l) :
    u64At img.us (us + 2) = BitVec.ofNat 64 l.length ∧ us + (Node.ls l).units ≤ img.us.length ∧
      4 ≤ (Node.ls l).units := by
  have hnd : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnd
  obtain ⟨-, hF⟩ := hok.arena.node us ent hent
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev] at hF h1
  have hu : 4 ≤ (Node.ls l).units := by
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false]
    omega
  refine ⟨hF.1, ?_, hu⟩
  simp only [Handle] at h1 ⊢
  omega

omit [XHost] in
/-- A constant node takes 8 units. -/
theorem hb_units_const (nm us : Handle) : (Node.e (NodeE.const nm us)).units = 8 := by
  simp [Node.units, Node.small, Node.words]

/-! ## The environment's CREC (8-byte words) -/

/-- `rax` written as the value it holds. -/
theorem hb_wpS_rax {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rax.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rax := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rax := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

omit [XHost] in
/-- `movl 4(%r15,%rax,4), %eax` at an application node `cur = rax`: its function child, unit `cur + 1`. -/
theorem hb_child {us : List (BitVec 32)} {r : BitVec 64} {cur f : Nat} (hr : r.toNat = cur)
    (hf : us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f) (hf32 : f < 2 ^ 32) :
    BitVec.setWidth 64 (us.getD (r.toNat + 1) 0#32) = BitVec.ofNat 64 f := by
  apply BitVec.eq_of_toNat_eq
  rw [hr, hf, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
theorem r_hbS (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n y R ra t).Region
      ((stepUC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 y R ra t) (.hbS sl ua hintA hA φc) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hHA, hSA, hφ, hrep, hacc⟩ := hpre
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have hspb := span_of_viewE hrep.1 hvb
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
  have hb32 : y.a.b < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlb
  xrunH hk
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD y.a.b 0#32) == 5#8) = false := by
      first | (rw [hbp] at h5; exact h5) | exact h5
    have hna : ∀ f x, vb ≠ .app f x := fun f x he => notApp_of_tag8 hrep.1.arena hlb h5' f x (by rw [hvb, he])
    xcut (.hbDone sl ua hintA hA φc y.a.b)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hbp, head_self hwf hvb hna, hlb, hHA, hSA, hφ, hrep, hacc⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega
  ·
    have h5 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 5#8›
    have h5' : BitVec.setWidth 8 (y.x.img.us.getD y.a.b 0#32) = 5#8 := by
      first | (rw [hbp] at h5; exact h5) | exact h5
    xcut (.hb sl ua hintA hA φc y.a.b)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hbp, rfl, hlb, hHA, hSA, hφ, hrep, hacc, isApp_of_tag8 hrep.1.arena hlb h5'⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega

set_option maxHeartbeats 16000000 in
theorem r_hb (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n y R ra t).Region
      ((stepUC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 y R ra t) (.hb sl ua hintA hA φc cur) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, happ, hlc, hHA, hSA, hφ, hrep, hacc, f, x, hvc⟩ := hpre
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  have hspc := span_of_viewE hrep.1 hvc
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
  have hfx : y.x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := (fields_of_viewE hrep.1.arena hvc).1
  obtain ⟨hh, hflt, hlf⟩ := head_app hwf hvc
  have hflt' : @LT.lt Nat instLTNat f cur := hflt
  have hf32 : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlf
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  have hspf := span_of_viewE hrep.1 hvf
  have hf64 : (BitVec.ofNat 64 f).toNat = f := by simp only [BitVec.toNat_ofNat]; omega
  xstep 2
  refine hb_wpS_rax (v := BitVec.ofNat 64 f) ?_ ?_
  · exact hb_child hax hfx hf32
  xrunH hk
  ·
    have h5 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 5#8›
    have h5' : BitVec.setWidth 8 (y.x.img.us.getD f 0#32) = 5#8 := by
      first | (rw [hf64] at h5; exact h5) | (rw [Nat.mod_eq_of_lt (by omega)] at h5; exact h5) | exact h5
    xcut (.hb sl ua hintA hA φc f)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, happ.trans hh, hlf, hHA, hSA, hφ, hrep, hacc, isApp_of_tag8 hrep.1.arena hlf h5'⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD f 0#32) == 5#8) = false := by
      first | (rw [hf64] at h5; exact h5) | (rw [Nat.mod_eq_of_lt (by omega)] at h5; exact h5) | exact h5
    have hna : ∀ g z, vf ≠ .app g z := fun g z he => notApp_of_tag8 hrep.1.arena hlf h5' g z (by rw [hvf, he])
    xcut (.hbDone sl ua hintA hA φc f)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, (happ.trans hh).trans (head_self hwf hvf hna), hlf, hHA, hSA, hφ, hrep, hacc⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega

set_option maxRecDepth 2000 in
set_option maxHeartbeats 16000000 in
theorem r_hbDone (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n y R ra t).Region
      ((stepUC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 y R ra t) (.hbDone sl ua hintA hA φc cur) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, hhd, hlc, hHA, hSA, hφ, hrep, hacc⟩ := hpre
  have hsl : cStackSlack = 1048576 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  obtain ⟨vc, hvc⟩ := Option.isSome_iff_exists.mp hlc
  obtain ⟨-, -, -, hcend, hc32⟩ := live_facts2 hrep.1 hvc
  have hspc := span_of_viewE hrep.1 hvc
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
  have hWr : WrOK s.regs.r14.toBitVec 4096 := by rw [h14, hS]; exact hwS
  have htc := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvc
  have hax' : s.regs.rax.toBitVec = BitVec.ofNat 64 cur := hb_bv hax
  have hcl : cur < y.x.img.us.length := by omega
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  have hSA' := slotsF_keep (sl' := (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64)) rfl rfl rfl rfl hSA
  xrunH hk
  ·
    have h4 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 4#8) = false›
    rw [hax] at h4
    have hnc : tagOf (.e vc) ≠ 4 := tag8_ne hrep.1.arena hvc h4
    have hHB := head_nonconst (fe := y.fe) hhd hvc (hb_nonconst_of_tag hnc)
    xcut (.disp (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) ua hintA hA false .opaque cur φc)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp,
        hHA, hSA', ⟨hhd, hlc, hHB.1, hHB.2, by decide⟩, slots_false hax' rfl, hφ, hrep, hacc⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    · omega
  ·
    have h4 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 4#8›
    rw [hax] at h4
    replace h4 := tag8_eq hrep.1.arena hvc (by decide : 4 < 32) h4
    obtain ⟨nm, us, rfl⟩ := hb_const_of_tag h4
    obtain ⟨⟨vn, hvn⟩, ⟨L, hL⟩, hnm32, hus32, hpk⟩ := hb_viewE_const2 hrep.1 hvc
    obtain ⟨hnmu, husu⟩ := hb_pack_units hpk hnm32 hus32
    have husu' : y.x.img.us.getD (cur + 3) 0#32 = BitVec.ofNat 32 us := husu
    obtain ⟨hLw, hLsp, hL4⟩ := hb_viewLs_len2 hrep.1 hL
    have hc8 : cur + 8 ≤ y.x.img.us.length := by rw [hb_units_const] at hcend; exact hcend
    have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 112) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
    have her : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.1
    have hrdi : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = nm := by
      rw [hax, hnmu, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hnw := ConLecheX86.F2.Prove.Env.name_word_lt_nat hrep.1 hvn
    have hdi4 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4 <
        y.x.img.us.length := by rw [hrdi]; omega
    have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
    have hSt : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hWr
    have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
      refine RdOK.within hSt ?_
      rw [X86WP.bv_add_sub_cancel_left]
      simp only [BitVec.toNat_ofNat]; omega
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
    simp only [Env.EnvCells]
    rw [← h14s]
    have hslot := hax'
    have hfl := hpk
    have hφc := hφ
    have h2F := @id (((([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64)).getD 5 0#64 = 0#64) rfl
    have hlsw := ha_viewLs_len2 hrep.1 hL
    have hlw4 := ha_viewLs_len_lt2 hrep.1 hL
    have hus3 : us + 3 < y.x.img.us.length := by have := hlsw.2.1; have := hlsw.2.2; omega
    have hLs : y.σ.store.lsLen? us = some L.length := by simp [Store.lsLen?, hL]
    obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
    xrunH hk
    ·
      xcut (.efB (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) ua hintA hA φc cur nm us default)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp, hrdi, hslot, h2F, hhd, hlc, hvc, hHA, hSA', hφ, hrep, hacc⟩
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
      all_goals omega
    ·
      rename_i hnz
      rw [hrdi] at hnz
      obtain ⟨c, hfv, hok⟩ := ConLecheX86.Hand.Prove.Env.FindInline.found her hvn rfl hnz
      have hrw : (BitVec.setWidth 64 (y.x.img.us.getD
          ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32)).toNat =
          (y.x.img.us.getD (nm + 4) 0#32).toNat := by
        rw [hrdi, BitVec.toNat_setWidth]; have := (y.x.img.us.getD (nm + 4) 0#32).isLt; omega
      generalize BitVec.setWidth 64 (y.x.img.us.getD
          ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32) = rW at hrw ⊢
      have ho32 := (y.x.img.us.getD (nm + 4) 0#32).isLt
      generalize (y.x.img.us.getD (nm + 4) 0#32).toNat = o at hok hrw ho32
      have hwE : RdOK y.x.env.eb (8 * y.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
      have hle : o + 6 ≤ y.x.env.ews.length := Nat.le_trans hok.1 her.et_le
      xrunH hk
      ·
        rename_i hk2
        rw [idx8 hrw ho32, byte8] at hk2
        have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 ≠ 2 := fun h => by rw [h] at hk2; exact absurd hk2 (by decide)
        have hnd := ha_kind_ndefn hok.2.2.2.2 hk2'
        obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) hhd hvc
          (by intro cv val h hh; rw [hfv] at hh; exact hnd cv val h (Option.some.inj hh))
        xcut (.disp (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) ua hintA hA false .opaque cur φc)
        · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp, hHA, hSA', ⟨hhd, hlc, hu, hh, by decide⟩, slots_false hslot h2F, hφ, hrep, hacc⟩
        · simp only [CutMem, FrameS, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          simp only [Env.EnvCells]
          rw [← h14s]
          xsep hm
        all_goals omega
      ·
        rename_i hk2
        rw [idx8 hrw ho32, byte8] at hk2
        have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 = 2 := (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
        obtain ⟨cv, val, hint, p, rfl, hD⟩ := rec_defn hok her.et_le hk2'
        have hu' := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).1
        have hh := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).2
        try rw [idx8 hrw ho32]
        generalize hL3 : ((([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64).set 6 (X86WP.Heap.putW ((([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64).getD 6 0#64) 0 .W32
            (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.ews.getD o 0#64))))).set 7 rW = sl3
        obtain ⟨hl3, hg3, hg4, hgk⟩ := two_sets (l := (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64)) (i := 6) (j := 7)
          (a := X86WP.Heap.putW ((([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64).getD 6 0#64) 0 .W32 (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.ews.getD o 0#64)))) (b := rW)
          rfl (by decide) (by decide) (by decide)
        rw [hL3] at hl3 hg3 hg4 hgk
        have hS0 : sl3.getD 1 0#64 = BitVec.ofNat 64 cur := (hgk 1 (by decide) (by decide)).trans hslot
        have hS3 : BitVec.setWidth 32 (sl3.getD (3 + 3 * 1) 0#64) = BitVec.ofNat 32 (2 + 256 * hcode hint) := by
          rw [show 3 + 3 * 1 = 6 from rfl, hg3]; exact (put32 _ _).trans (kh32 hk2' hD.code)
        have hS4 : hcode hint = 2 → PlaceAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x.env (sl3.getD (4 + 3 * 1) 0#64) (hht hint) := by
          intro hc2
          rw [show 4 + 3 * 1 = 7 from rfl, hg4]
          exact ⟨y.x.env, HEq.rfl, place_of_env rfl hle (hD.height hc2) (show rW = BitVec.ofNat 64 o by rw [← hrw, BitVec.ofNat_toNat, BitVec.setWidth_eq])⟩
        have h2F3 : sl3.getD 5 0#64 = 0#64 := (hgk 5 (by decide) (by decide)).trans h2F
        have hSA3 := slotsF_keep (hgk 0 (by decide) (by decide)) (hgk 2 (by decide) (by decide)) (hgk 3 (by decide) (by decide)) (hgk 4 (by decide) (by decide)) hSA'
        clear hL3
        have hp32 := hD.list_lt
        have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
        have hpl := hD.list_in
        have hlps32 := hD.count_lt
        refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
        · exact (ha_hi32_read (j := o + 1) (by rw [hrw]) rfl).trans (congrArg (BitVec.ofNat 64) hD.list)
        xstep 1
        refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
        · exact (ha_lo32_read (j := p) (by first | omega |
            (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hD.count])
        xstep 1
        refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
        · exact ha_unit_hi hax hfl hnm32 hus32
        have hus64 : (BitVec.ofNat 64 us).toNat = us := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
        xrunH hk
        ·
          rename_i hcmp
          have hne : cv.lps.length ≠ L.length := by
            first
            | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
            | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (false, y.σ) := by
            rw [hu', show (L.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
          xcut (.disp sl3 ua hintA hA false hint cur φc)
          · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hl3, hbx, hbp, hHA, hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, slots_false hS0 h2F3, hφ, hrep, hacc⟩
          · simp only [CutMem, FrameS, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            simp only [Env.EnvCells]
            rw [← h14s]
            xsep hm
          all_goals omega
        ·
          rename_i hcmp
          have heq : cv.lps.length = L.length := by
            first
            | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
            | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (true, y.σ) := by
            rw [hu', heq, beq_self_eq_true]
          xcut (.disp (sl3.set 5 1#64) ua hintA hA true hint cur φc)
          · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, (by first | exact hl3 | exact (List.length_set ..).trans hl3), hbx, hbp, hHA, flag_keep hl3 hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, (flag_set hl3 (by decide) hS0 hS3 hS4).2, hφ, hrep, hacc⟩
          · simp only [CutMem, FrameS, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            simp only [Env.EnvCells]
            rw [← h14s]
            xsep hm
          all_goals omega

set_option maxRecDepth 2000 in
set_option maxHeartbeats 16000000 in
/-- **The look-up out of line**: `env_find`'s answer; no constant: on without it; else its record, of ENV or of the overlay. -/
theorem r_efB (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur nm us : Nat) (c0 : CInfoH) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n y R ra t).Region ((stepUC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 y R ra t) (.efB sl ua hintA hA φc cur nm us c0) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hrdi, hslot, h2F, hhd, hlc, hvc, hHA, hSA', hφc, hrep, hacc⟩ := hpre
  have hsl : cStackSlack = 1048576 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hwf := hrep.1.wf
  have hspc := span_of_viewE hrep.1 hvc
  have hcur1 : 1 ≤ cur := hspc.1
  have hcur32 : cur < 2 ^ 32 := hspc.2.2.2
  have hcur64 : (BitVec.ofNat 64 cur).toNat = cur := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨⟨hwS0, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : WrOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  obtain ⟨-, -, hnm32, hus32, hfl⟩ := ha_viewE_const2 hrep.1 hvc
  have hc8 : cur + 8 ≤ y.x.img.us.length := by
    have hcend := (ConLecheX86.Prove.Store.live_facts2 hrep.1 hvc).2.2.2.1
    have hu8 : (Node.e (NodeE.const nm us)).units = 8 := by simp [Node.units, Node.small, Node.words]
    rw [hu8] at hcend; exact hcend
  obtain ⟨hnmlt, ⟨nv, hvn⟩, ⟨L, hL⟩⟩ := ha_const_parts hwf hvc
  have her : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.1
  have hwE : WrOK y.x.env.eb (8 * y.x.env.ews.length) := hacc.2.2.1.1
  have hwR : WrOK y.x.env.rb (8 * y.x.env.rws.length) := hacc.2.2.1.2.2.2
  have hlsw := ha_viewLs_len2 hrep.1 hL
  have hlw4 := ha_viewLs_len_lt2 hrep.1 hL
  have hus3 : us + 3 < y.x.img.us.length := by have := hlsw.2.1; have := hlsw.2.2; omega
  have hLs : y.σ.store.lsLen? us = some L.length := by simp [Store.lsLen?, hL]
  obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl] at hmem ⊢
  simp only [Env.EnvCells] at hmem ⊢
  rw [← h14s] at hmem ⊢
  have hSt : RdOK s.regs.r14.toBitVec 4096 := by rw [h14s]; exact RdOK.of_wr hwS0
  have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
    refine RdOK.within hSt ?_
    rw [X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  xrunH hk
  refine F2.Prove.F7.wpS_callEnvFind W (F := ?F2) (by xtgt) hc.find y y.x y.σ φc emp nm ?hmem ?h14
    ?h15 ?hrdi ⟨nv, hvn⟩ hrep ?hφ hacc ?harea ?hlo8 ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [KAt, KCells, StoreCells2]
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl]
    simp only [Env.EnvCells]
    rw [← h15s, ← h14s]; xent
  case h14 => exact h14s
  case h15 => exact h15s
  case hrdi => exact hrdi
  case hφ => have : fuelTop = 4611686018427387904 := rfl; omega
  case harea => exact harea'
  case hlo8 => show y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept
      (by first | exact any_absorb hm' | exact any_absorb (any_absorb hm') |
        exact any_absorb (any_absorb (any_absorb hm')))))
  case hret =>
    intro s2 φ' hφ' hfa hrdi2 h9 h10 h11
    simp only [KAt, KCells, StoreCells2]
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl, ← h15s]
    simp only [Env.EnvCells]
    rw [← h14s]
    cases hfv : y.fe.findV y.σ.store nm with
    | none =>
      simp only [FindAns, hfv] at hfa
      obtain ⟨hr0, hd0⟩ := hfa
      obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) hhd hvc
        (by intro cv val h hh; rw [hfv] at hh; cases hh)
      rw [ha_regs_eq hr0 hd0]
      xrunH hk
      xcut (.disp [v0, v1, v2, v3, v4, v5, v6, v7] ua hintA hA false .opaque cur φ')
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hHA, hSA', ⟨hhd, hlc, hu, hh, by decide⟩, slots_false hslot h2F, (Nat.le_trans hφ' hφc), hrep, hacc⟩
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
      all_goals omega
    | some c =>
      simp only [FindAns, hfv] at hfa
      have hne0 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero her hfa
      obtain ⟨o, ⟨hra, hrd, hok⟩ | ⟨hra, hrd, hok⟩⟩ := hfa
      ·
        have ho6 := hok.1
        have hle : o + 6 ≤ y.x.env.ews.length := Nat.le_trans ho6 her.et_le
        have hgeo := her.eb_geom
        have ho32 : o < 2 ^ 32 := by have := her.ews_cap; omega
        have h8o : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o := by simp only [BitVec.toNat_ofNat]; omega
        have h8 : (BitVec.ofNat 64 (8 * o)).toNat / 8 = o := by rw [h8o]; omega
        rw [ha_regs_eq hra hrd]
        rw [hra] at hne0
        xrunH hk
        all_goals try (rename_i h0; exact absurd h0 hne0)
        ·
          rename_i hk2
          rw [h8, byte8] at hk2
          have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 ≠ 2 := fun h => by rw [h] at hk2; exact absurd hk2 (by decide)
          have hnd := ha_kind_ndefn hok.2.2.2.2 hk2'
          obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) hhd hvc
            (by intro cv val h hh; rw [hfv] at hh; exact hnd cv val h (Option.some.inj hh))
          xcut (.disp [v0, v1, v2, v3, v4, v5, v6, v7] ua hintA hA false .opaque cur φ')
          · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hHA, hSA', ⟨hhd, hlc, hu, hh, by decide⟩, slots_false hslot h2F, (Nat.le_trans hφ' hφc), hrep, hacc⟩
          · simp only [CutMem, FrameS, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            simp only [Env.EnvCells]
            rw [← h14s]
            xsep hm
          all_goals omega
        ·
          have hk2 : BitVec.setWidth 8 (y.x.env.ews.getD ((BitVec.ofNat 64 (8 * o)).toNat / 8) 0#64) = 2#8 := by assumption
          rw [h8, byte8] at hk2
          have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 = 2 := (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
          obtain ⟨cv, val, hint, p, rfl, hD⟩ := rec_defn hok her.et_le hk2'
          have hu' := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).1
          have hh := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).2
          try rw [h8]
          generalize hL3 : ([v0, v1, v2, v3, v4, v5, v6, v7].set 6 (X86WP.Heap.putW ([v0, v1, v2, v3, v4, v5, v6, v7].getD 6 0#64) 0 .W32
              (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.ews.getD o 0#64))))).set 7 ((BitVec.ofNat 64 (8 * o)).sshiftRight 3) = sl3
          obtain ⟨hl3, hg3, hg4, hgk⟩ := two_sets (l := [v0, v1, v2, v3, v4, v5, v6, v7]) (i := 6) (j := 7)
            (a := X86WP.Heap.putW ([v0, v1, v2, v3, v4, v5, v6, v7].getD 6 0#64) 0 .W32 (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.ews.getD o 0#64)))) (b := ((BitVec.ofNat 64 (8 * o)).sshiftRight 3))
            rfl (by decide) (by decide) (by decide)
          rw [hL3] at hl3 hg3 hg4 hgk
          have hS0 : sl3.getD 1 0#64 = BitVec.ofNat 64 cur := (hgk 1 (by decide) (by decide)).trans hslot
          have hS3 : BitVec.setWidth 32 (sl3.getD (3 + 3 * 1) 0#64) = BitVec.ofNat 32 (2 + 256 * hcode hint) := by
            rw [show 3 + 3 * 1 = 6 from rfl, hg3]; exact (put32 _ _).trans (kh32 hk2' hD.code)
          have hS4 : hcode hint = 2 → PlaceAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x.env (sl3.getD (4 + 3 * 1) 0#64) (hht hint) := by
            intro hc2
            rw [show 4 + 3 * 1 = 7 from rfl, hg4]
            exact ⟨y.x.env, HEq.rfl, place_of_env_sar ho32 hle (hD.height hc2)⟩
          have h2F3 : sl3.getD 5 0#64 = 0#64 := (hgk 5 (by decide) (by decide)).trans h2F
          have hSA3 := slotsF_keep (hgk 0 (by decide) (by decide)) (hgk 2 (by decide) (by decide)) (hgk 3 (by decide) (by decide)) (hgk 4 (by decide) (by decide)) hSA'
          clear hL3
          have hp32 := hD.list_lt
          have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
          have hpl := hD.list_in
          have hlps32 := hD.count_lt
          refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
          · exact (ha_hi32_read (j := o + 1) (by rw [h8o]; omega) (by rw [h8o]; omega)).trans (congrArg (BitVec.ofNat 64) hD.list)
          xstep 1
          refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
          · exact (ha_lo32_read (j := p) (by first | omega |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hD.count])
          xstep 1
          refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
          · exact hS0
          xstep 1
          refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
          · exact ha_unit_hi hcur64 hfl hnm32 hus32
          have hus64 : (BitVec.ofNat 64 us).toNat = us := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
          xrunH hk
          ·
            rename_i hcmp
            have hne : cv.lps.length ≠ L.length := by
              first
              | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                  (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
              | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                  (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
            have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (false, y.σ) := by
              rw [hu', show (L.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
            xcut (.disp sl3 ua hintA hA false hint cur φ')
            · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hl3, hbx, hbp, hHA, hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, slots_false hS0 h2F3, (Nat.le_trans hφ' hφc), hrep, hacc⟩
            · simp only [CutMem, FrameS, KCells, StoreCells2]
              rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
              simp only [Env.EnvCells]
              rw [← h14s]
              xsep hm
            all_goals omega
          ·
            rename_i hcmp
            have heq : cv.lps.length = L.length := by
              first
              | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                  (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
              | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                  (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
            have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (true, y.σ) := by
              rw [hu', heq, beq_self_eq_true]
            xcut (.disp (sl3.set 5 1#64) ua hintA hA true hint cur φ')
            · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, (by first | exact hl3 | exact (List.length_set ..).trans hl3), hbx, hbp, hHA, flag_keep hl3 hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, (flag_set hl3 (by decide) hS0 hS3 hS4).2, (Nat.le_trans hφ' hφc), hrep, hacc⟩
            · simp only [CutMem, FrameS, KCells, StoreCells2]
              rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
              simp only [Env.EnvCells]
              rw [← h14s]
              xsep hm
            all_goals omega
      ·
        have ho6 := hok.1
        have hle : o + 6 ≤ y.x.env.rws.length := Nat.le_trans ho6 her.rt_le
        have hgeo := her.rb_geom
        have ho32 : o < 2 ^ 32 := by have := her.rws_len; have h2 : ConLecheX86.Prove.Env.RECW < 2 ^ 32 := (by decide); omega
        have h8o : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o := by simp only [BitVec.toNat_ofNat]; omega
        have h8 : (BitVec.ofNat 64 (8 * o)).toNat / 8 = o := by rw [h8o]; omega
        rw [ha_regs_eq hra hrd]
        rw [hra] at hne0
        xrunH hk
        all_goals try (rename_i h0; exact absurd h0 hne0)
        ·
          rename_i hk2
          rw [h8, byte8] at hk2
          have hk2' : fld (y.x.env.rws.getD o 0#64) 0 8 ≠ 2 := fun h => by rw [h] at hk2; exact absurd hk2 (by decide)
          have hnd := ha_kind_ndefn hok.2.2.2.2 hk2'
          obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) hhd hvc
            (by intro cv val h hh; rw [hfv] at hh; exact hnd cv val h (Option.some.inj hh))
          xcut (.disp [v0, v1, v2, v3, v4, v5, v6, v7] ua hintA hA false .opaque cur φ')
          · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hHA, hSA', ⟨hhd, hlc, hu, hh, by decide⟩, slots_false hslot h2F, (Nat.le_trans hφ' hφc), hrep, hacc⟩
          · simp only [CutMem, FrameS, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            simp only [Env.EnvCells]
            rw [← h14s]
            xsep hm
          all_goals omega
        ·
          have hk2 : BitVec.setWidth 8 (y.x.env.rws.getD ((BitVec.ofNat 64 (8 * o)).toNat / 8) 0#64) = 2#8 := by assumption
          rw [h8, byte8] at hk2
          have hk2' : fld (y.x.env.rws.getD o 0#64) 0 8 = 2 := (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
          obtain ⟨cv, val, hint, p, rfl, hD⟩ := rec_defn hok her.rt_le hk2'
          have hu' := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).1
          have hh := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).2
          try rw [h8]
          generalize hL3 : ([v0, v1, v2, v3, v4, v5, v6, v7].set 6 (X86WP.Heap.putW ([v0, v1, v2, v3, v4, v5, v6, v7].getD 6 0#64) 0 .W32
              (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.rws.getD o 0#64))))).set 7 ((y.x.env.rb + BitVec.ofNat 64 (8 * o) - y.x.env.eb).sshiftRight 3) = sl3
          obtain ⟨hl3, hg3, hg4, hgk⟩ := two_sets (l := [v0, v1, v2, v3, v4, v5, v6, v7]) (i := 6) (j := 7)
            (a := X86WP.Heap.putW ([v0, v1, v2, v3, v4, v5, v6, v7].getD 6 0#64) 0 .W32 (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.rws.getD o 0#64)))) (b := ((y.x.env.rb + BitVec.ofNat 64 (8 * o) - y.x.env.eb).sshiftRight 3))
            rfl (by decide) (by decide) (by decide)
          rw [hL3] at hl3 hg3 hg4 hgk
          have hS0 : sl3.getD 1 0#64 = BitVec.ofNat 64 cur := (hgk 1 (by decide) (by decide)).trans hslot
          have hS3 : BitVec.setWidth 32 (sl3.getD (3 + 3 * 1) 0#64) = BitVec.ofNat 32 (2 + 256 * hcode hint) := by
            rw [show 3 + 3 * 1 = 6 from rfl, hg3]; exact (put32 _ _).trans (kh32 hk2' hD.code)
          have hS4 : hcode hint = 2 → PlaceAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x.env (sl3.getD (4 + 3 * 1) 0#64) (hht hint) := by
            intro hc2
            rw [show 4 + 3 * 1 = 7 from rfl, hg4]
            exact ⟨y.x.env, HEq.rfl, place_of_ovl her.rb_eb hle (hD.height hc2)⟩
          have h2F3 : sl3.getD 5 0#64 = 0#64 := (hgk 5 (by decide) (by decide)).trans h2F
          have hSA3 := slotsF_keep (hgk 0 (by decide) (by decide)) (hgk 2 (by decide) (by decide)) (hgk 3 (by decide) (by decide)) (hgk 4 (by decide) (by decide)) hSA'
          clear hL3
          have hp32 := hD.list_lt
          have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
          have hpl := hD.list_in
          have hlps32 := hD.count_lt
          refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
          · exact (ha_hi32_read (j := o + 1) (by rw [h8o]; omega) (by rw [h8o]; omega)).trans (congrArg (BitVec.ofNat 64) hD.list)
          xstep 1
          refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
          · exact (ha_lo32_read (j := p) (by first | omega |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hD.count])
          xstep 1
          refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
          · exact hS0
          xstep 1
          refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
          · exact ha_unit_hi hcur64 hfl hnm32 hus32
          have hus64 : (BitVec.ofNat 64 us).toNat = us := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
          xrunH hk
          ·
            rename_i hcmp
            have hne : cv.lps.length ≠ L.length := by
              first
              | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                  (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
              | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                  (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
            have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (false, y.σ) := by
              rw [hu', show (L.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
            xcut (.disp sl3 ua hintA hA false hint cur φ')
            · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hl3, hbx, hbp, hHA, hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, slots_false hS0 h2F3, (Nat.le_trans hφ' hφc), hrep, hacc⟩
            · simp only [CutMem, FrameS, KCells, StoreCells2]
              rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
              simp only [Env.EnvCells]
              rw [← h14s]
              xsep hm
            all_goals omega
          ·
            rename_i hcmp
            have heq : cv.lps.length = L.length := by
              first
              | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                  (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
              | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                  (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
            have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (true, y.σ) := by
              rw [hu', heq, beq_self_eq_true]
            xcut (.disp (sl3.set 5 1#64) ua hintA hA true hint cur φ')
            · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, (by first | exact hl3 | exact (List.length_set ..).trans hl3), hbx, hbp, hHA, flag_keep hl3 hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, (flag_set hl3 (by decide) hS0 hS3 hS4).2, (Nat.le_trans hφ' hφc), hrep, hacc⟩
            · simp only [CutMem, FrameS, KCells, StoreCells2]
              rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
              simp only [Env.EnvCells]
              rw [← h14s]
              xsep hm
            all_goals omega

end Regions

end

end ConLecheX86.F2.Prove.F7.Step
