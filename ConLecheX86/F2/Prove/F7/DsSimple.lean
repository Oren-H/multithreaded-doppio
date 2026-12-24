import ConLecheX86.F2.Prove.F7.DefeqStuckCuts
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.DefeqStuck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.DefeqStuck

/-- `viewE?` from `node?`. -/
theorem view_of_nodeE {st : Store} {h : Handle} {v : NodeE} (hn : st.node? h = some (.e v)) :
    st.viewE? h = some v := by
  unfold Store.viewE?; rw [hn]

/-- A `lam` node `lam ty body`: both children are live and below `2^32`, and units `h+1`, `h+2` hold them. -/
theorem viewE_lam {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h ty bd : Handle}
    (hv : st.viewE? h = some (.lam ty bd)) :
    LiveE st ty ∧ LiveE st bd ∧ ty < 2 ^ 32 ∧ bd < 2 ^ 32 ∧
      img.us.getD (h + 1) 0 = BitVec.ofNat 32 ty ∧ img.us.getD (h + 2) 0 = BitVec.ofNat 32 bd := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
  rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hd
  have hd2 : (opt2 ConLeche.Expr.lam (st.decodeE ty) (st.decodeE bd)).isSome := by simpa using hd
  have hts : (st.decodeE ty).isSome ∧ (st.decodeE bd).isSome := by
    cases h1 : st.decodeE ty <;> cases h2 : st.decodeE bd <;> simp_all [opt2]
  obtain ⟨vt, hvt⟩ := live_of_decodeE hts.1
  obtain ⟨vb, hvb⟩ := live_of_decodeE hts.2
  refine ⟨?_, ?_, (handle_bounds hok.wf hvt).2, (handle_bounds hok.wf hvb).2, ?_⟩
  · show (st.viewE? ty).isSome; rw [view_of_nodeE hvt]; rfl
  · show (st.viewE? bd).isSome; rw [view_of_nodeE hvb]; rfl
  · obtain ⟨ent, he, hn⟩ := viewE_entry hv
    have hf := (hok.arena.node h ent he).2
    rw [hn] at hf
    exact hf

/-- An `fvar` node `fvar i ty`: the index and the type are below `2^32`, and units `h+2`, `h+3` hold them. -/
theorem viewE_fvar {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h i ty : Handle}
    (hv : st.viewE? h = some (.fvar i ty)) :
    i < 2 ^ 32 ∧ ty < 2 ^ 32 ∧
      img.us.getD (h + 2) 0 = BitVec.ofNat 32 i ∧ img.us.getD (h + 3) 0 = BitVec.ofNat 32 ty := by
  obtain ⟨ent, he, hn⟩ := viewE_entry hv
  have hfits := hok.wf.fits h ent he
  rw [hn] at hfits
  have hty : (st.decodeE ty).isSome := by
    have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
    rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hd
    simpa using hd
  obtain ⟨vt, hvt⟩ := live_of_decodeE hty
  have hi : i < 2 ^ 32 := by simpa [Node.fits] using hfits
  have hty32 : ty < 2 ^ 32 := (handle_bounds hok.wf hvt).2
  refine ⟨hi, hty32, ?_⟩
  have hf := (hok.arena.node h ent he).2
  rw [hn] at hf
  exact u64At_pack (show u64At img.us (h + 2) = pack i ty from hf) hi hty32

/-- Two arena units that a 32-bit `cmpl` found equal hold the same number. -/
theorem sc_unit_inj {u v : BitVec 32} {i j : Nat} (hu : u = BitVec.ofNat 32 i) (hv : v = BitVec.ofNat 32 j)
    (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) (h : u = v) : i = j := by
  have h' := congrArg BitVec.toNat h
  rw [hu, hv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h'
  exact h'

/-- Two arena units that a 32-bit `cmpl` found different hold different numbers. -/
theorem sc_unit_ne {u v : BitVec 32} {i j : Nat} (hu : u = BitVec.ofNat 32 i) (hv : v = BitVec.ofNat 32 j)
    (h : (u == v) = false) : i ≠ j := by
  intro he
  subst he
  rw [hu, hv] at h
  simp at h

/-- The tag a dispatch's `cmpl $m` found different from `m`. -/
theorem tag_ne {r : BitVec 64} {c m : Nat} (h : r.toNat = c) (hm : m < 2 ^ 32)
    (hb : (BitVec.setWidth 32 r == BitVec.ofNat 32 m) = false) : c ≠ m := by
  intro he
  have h1 : BitVec.setWidth 32 r = BitVec.ofNat 32 m := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, h, he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
  rw [h1] at hb
  simp at hb

/-- The tag a dispatch's `cmpl $m` found equal to `m`. -/
theorem tag_eq {r : BitVec 64} {c m : Nat} (h : r.toNat = c) (hc : c < 2 ^ 32) (hm : m < 2 ^ 32)
    (hb : BitVec.setWidth 32 r = BitVec.ofNat 32 m) : c = m := by
  have h' := congrArg BitVec.toNat hb
  rw [BitVec.toNat_setWidth, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hm] at h'
  exact h'

/-- Every expression tag fits in a byte. -/
theorem tagOf_lt (v : NodeE) : tagOf (Node.e v) < 256 := by cases v <;> simp [tagOf]

/-! ## The model: the arm the two views select -/

/-- `viewE h` reads the node and leaves the state. -/
theorem view_run {h : Handle} {v : NodeE} {σ : RState} (hv : σ.store.viewE? h = some v) :
    ConLecheX86.Model.viewE h σ = .ok (v, σ) :=
  ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩

/-- **Arm 5** (both `fvar`): the indices decide. -/
theorem ds_fvar {e : Bool} {k : KnotH} {fe : EnvV} {d : Nat} {a b i ti j tj : Handle} {σ : RState}
    (ha : σ.store.viewE? a = some (.fvar i ti)) (hb : σ.store.viewE? b = some (.fvar j tj)) :
    M3c.defeqStuckHF2 e k fe d a b σ =
      (if M3c.sameVar a b i j then (pure true : RM Bool) else M3c.stuckIrrelHF2 e k fe d a b) σ := by
  unfold M3c.defeqStuckHF2
  rw [RM.bind_ok (view_run ha), RM.bind_ok (view_run hb)]

/-- **Arm 5**, one variable: the answer is `true` and the state does not move. -/
theorem ds_fvar_eq {e : Bool} {k : KnotH} {fe : EnvV} {d : Nat} {a b i ti j tj : Handle} {σ : RState}
    (ha : σ.store.viewE? a = some (.fvar i ti)) (hb : σ.store.viewE? b = some (.fvar j tj))
    (hij : M3c.sameVar a b i j = true) : M3c.defeqStuckHF2 e k fe d a b σ = .ok (true, σ) := by
  rw [ds_fvar ha hb, hij]; rfl

theorem ds_fvar_ne {e : Bool} {k : KnotH} {fe : EnvV} {d : Nat} {a b i ti j tj : Handle} {σ : RState}
    (ha : σ.store.viewE? a = some (.fvar i ti)) (hb : σ.store.viewE? b = some (.fvar j tj))
    (hij : M3c.sameVar a b i j = false) : M3c.defeqStuckHF2 e k fe d a b σ = M3c.stuckIrrelHF2 e k fe d a b σ := by
  rw [ds_fvar ha hb, hij]; rfl

/-- Below `2^29` the number says which variable it is. -/
theorem sameVar_low {a b i j : Nat} (hi : i < 2 ^ 29) : M3c.sameVar a b i j = (i == j) := by unfold M3c.sameVar; exact ite_eq_left hi

/-- From `2^29` on the node says it. -/
theorem sameVar_named {a b i j : Nat} (hi : ¬ i < 2 ^ 29) : M3c.sameVar a b i j = (a == b) := by unfold M3c.sameVar; exact ite_eq_right hi

/-- **The last arm** reached from `a` an `fvar` and `b` neither an `fvar` nor a λ. -/
theorem ds_fvar_other {e : Bool} {k : KnotH} {fe : EnvV} {d : Nat} {a b i ti : Handle} {vb : NodeE}
    {σ : RState} (ha : σ.store.viewE? a = some (.fvar i ti)) (hb : σ.store.viewE? b = some vb)
    (h2 : tagOf (.e vb) ≠ 2) (h6 : tagOf (.e vb) ≠ 6) :
    M3c.defeqStuckHF2 e k fe d a b σ = M3c.stuckIrrelHF2 e k fe d a b σ := by
  unfold M3c.defeqStuckHF2
  rw [RM.bind_ok (view_run ha), RM.bind_ok (view_run hb)]
  cases vb <;> first | rfl | exact absurd rfl h2 | exact absurd rfl h6

/-- **Arm 8** (`a` a λ): `eta_cert` on the λ's two children and the other side. -/
theorem ds_lam_a {e : Bool} {k : KnotH} {fe : EnvV} {d : Nat} {a b ty bd : Handle} {vb : NodeE}
    {σ : RState} (ha : σ.store.viewE? a = some (.lam ty bd)) (hb : σ.store.viewE? b = some vb) :
    M3c.defeqStuckHF2 e k fe d a b σ =
      (do if ← M3c.etaCertHF2 k d ty bd b then pure true else M3c.stuckIrrelHF2 e k fe d a b) σ := by
  unfold M3c.defeqStuckHF2
  rw [RM.bind_ok (view_run ha), RM.bind_ok (view_run hb)]

/-- **Arm 9** (`b` a λ, `a` not one): `eta_cert` with `a` as the third argument. -/
theorem ds_lam_b {e : Bool} {k : KnotH} {fe : EnvV} {d : Nat} {a b ty bd : Handle} {va : NodeE}
    {σ : RState} (ha : σ.store.viewE? a = some va) (hna : tagOf (.e va) ≠ 6)
    (hb : σ.store.viewE? b = some (.lam ty bd)) :
    M3c.defeqStuckHF2 e k fe d a b σ =
      (do if ← M3c.etaCertHF2 k d ty bd a then pure true else M3c.stuckIrrelHF2 e k fe d a b) σ := by
  unfold M3c.defeqStuckHF2
  rw [RM.bind_ok (view_run ha), RM.bind_ok (view_run hb)]
  cases va <;> first | rfl | exact absurd rfl hna

/-! ## The regions -/

section Regions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 1000000 in
theorem r_lam_a {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) (n : Nat)
    (hec : (etaCertC V K n).Meets 0 (Kraken.Labels.label! "eta_cert"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (va vb : NodeE) :
    (cuts V K n x R ra t).Region ((armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t) (.lamA va vb) := by
  have hb8 : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b8
      (k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++
        ConLecheX86.F2.Prove.F7.DefeqStuck.b5 ++ (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m) ++ (ConLecheX86.F2.Prove.F7.DefeqStuck.b7 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7f ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7g ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7h ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7i ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7j)).length) :=
    X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left
      (X86WP.infix_append_left (X86WP.infix_append_left hk))))
  intro s hpre m hmem
  obtain ⟨⟨hregs, hst, hva, hvb⟩, hta⟩ := hpre
  obtain ⟨w0, hm0⟩ := hmem
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := hregs.1
  have hbx : s.regs.rbx.toBitVec.toNat = x.a.a := hregs.2.1
  have hbp : s.regs.rbp.toBitVec.toNat = x.a.b := hregs.2.2.1
  have hr12 : s.regs.r12.toBitVec.toNat = x.a.d := hregs.2.2.2.1
  have h14 : s.regs.r14 = t.regs.r14 := hregs.2.2.2.2.1
  have h15 : s.regs.r15 = t.regs.r15 := hregs.2.2.2.2.2.1
  have hdf : s.df = false := hregs.2.2.2.2.2.2.1
  have hkept : Kept t s := hregs.2.2.2.2.2.2.2.1
  have hal : s.regs.rsp.toBitVec.toNat % 16 = 0 := hregs.2.2.2.2.2.2.2.2
  have hrlt := t.regs.rsp.toBitVec.isLt
  obtain ⟨hS, hB, ⟨-, -, -, hla, hlb⟩, hrep0, hφn, hφt, hlim, -⟩ := hst.1
  obtain ⟨hacc0, -, harea⟩ := hst.2.1
  have hroom : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat := hst.2.2.2.2.2.2.2
  have h48 : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hroom; lia
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hsr0, hsw0⟩ := harea.guard (slack := 40) (by lia)
  have hsr : RdOK s.regs.rsp.toBitVec 48 := by rw [hsp]; exact hsr0
  have hsw : WrOK s.regs.rsp.toBitVec 48 := by rw [hsp]; exact hsw0
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  obtain ⟨ty, bd, rfl⟩ : ∃ ty bd, va = .lam ty bd := by cases va <;> simp [tagOf] at hta ⊢
  obtain ⟨hlty, hlbd, hty32, hbd32, hw1⟩ := viewE_lam hrep0.1 hva
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep0.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep0.1.wf
  have hspana : x.a.a + 3 ≤ x.x.img.us.length := viewE_span hrep0.1 hva
  have hBacc : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15']; exact hacc0.1.2.1
  have hBrd : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hBacc
  have hbxl1 : s.regs.rbx.toBitVec.toNat + 1 < x.x.img.us.length := by
    rw [hbx]; exact Nat.lt_of_lt_of_le (by lia) hspana
  have hbxl2 : s.regs.rbx.toBitVec.toNat + 2 < x.x.img.us.length := by
    rw [hbx]; exact Nat.lt_of_lt_of_le (by lia) hspana
  refine X86WP.Loop.region_enter_at (b := ConLecheX86.F2.Prove.F7.DefeqStuck.b8) (l := "defeq_stuck__lam_a")
    (M := SepProp.Satisfies (DsMem V x R ra t s.regs.rsp.toBitVec x.x x.φ w0))
    hb8 (X86WP.Loop.label_head hb8 rfl) (X86WP.Loop.fall_key _ _) hm0 ?_
  simp only [DsMem, KCells, StoreCells2]
  rw [← h15', ← h14']
  xrun hk
  xcallK2 hec with (ConLecheX86.F2.Prove.F7.KArgs.next V x x.x x.σ x.φ (⟨ty, bd, x.a.b, x.a.d⟩ : EtaArgs)) (frame := F1)
  case hmem =>
    simp only [KAt, emp_sepConj, KCells, StoreCells2]
    rw [← h15', ← h14']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    refine ⟨?_, ?_, zx32 hbp hb32, hr12, hlty, hlbd, hlb⟩
    · rw [hbx]; exact unit_val hw1.1 hty32
    · rw [hbx]; exact unit_val hw1.2 hbd32
  case hrep => exact hrep0
  case hn => exact hφn
  case htop => exact hφt
  case hlo => exact hlim
  case hneed =>
    show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
    lia
  case hacc => exact hacc0
  case hxacc => trivial
  case harea =>
    have hbel := harea.below (n := 48) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hbel
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept
      (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hrun1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    xrun hk
    ·
      have hbb : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
      have hv := resB_true (r := s1.regs.rax.toBitVec) hres1 hbb
      subst hv
      xcut (Cut.tr σ1 x1 φ1)
      case pre =>
        exact ⟨⟨hsp, hbx, hbp, hr12, h14, h15, rfl, hkept, hal⟩,
          ⟨hst.1, hst.2.1, hrep1, hgeo1, hext1, hφ1, hext1_pk, hroom⟩,
          (ds_lam_a hva hvb).trans (RM.ite_true hrun1)⟩
      case mem =>
        refine ⟨w0, ?_⟩
        simp only [DsMem]
        simp only [KAt, emp_sepConj] at hm
        xsep hm
      case meas => exact (by decide : (5 : Nat) < 20)
    have hbb : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
    have hv := resB_false (r := s1.regs.rax.toBitVec) hres1 hbb
    subst hv
    xcut (Cut.irrel σ1 x1 φ1)
    case pre =>
      refine ⟨⟨hsp, hbx, hbp, hr12, h14, h15, rfl, hkept, hal⟩,
        ⟨hst.1, hst.2.1, hrep1, hgeo1, hext1, hφ1, hext1_pk, hroom⟩, ?_⟩
      intro v σ' h
      exact ((ds_lam_a hva hvb).trans (RM.ite_false hrun1)).trans h
    case mem =>
      refine ⟨w0, ?_⟩
      simp only [DsMem]
      simp only [KAt, emp_sepConj] at hm
      xsep hm
    case meas => exact (by decide : (10 : Nat) < 20)

set_option maxHeartbeats 1000000 in
theorem r_lam_b {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) (n : Nat)
    (hec : (etaCertC V K n).Meets 0 (Kraken.Labels.label! "eta_cert"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (va vb : NodeE) :
    (cuts V K n x R ra t).Region ((armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t) (.lamB va vb) := by
  have hb9 : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b9
      (k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++
        ConLecheX86.F2.Prove.F7.DefeqStuck.b5 ++ (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m) ++ (ConLecheX86.F2.Prove.F7.DefeqStuck.b7 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7f ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7g ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7h ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7i ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7j) ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b8).length) :=
    X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left
      (X86WP.infix_append_left hk)))
  have hb10 : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b10
      (k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++
        ConLecheX86.F2.Prove.F7.DefeqStuck.b5 ++ (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m) ++ (ConLecheX86.F2.Prove.F7.DefeqStuck.b7 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7f ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7g ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7h ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7i ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7j) ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b8).length +
        ConLecheX86.F2.Prove.F7.DefeqStuck.b9.length) :=
    X86WP.infix_append_left (X86WP.Loop.infix_right_at (X86WP.infix_append_left (X86WP.infix_append_left hk))
      (by simp only [List.length_append, Nat.add_assoc]))
  intro s hpre m hmem
  obtain ⟨⟨hregs, hst, hva, hvb⟩, hna, htb⟩ := hpre
  obtain ⟨w0, hm0⟩ := hmem
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := hregs.1
  have hbx : s.regs.rbx.toBitVec.toNat = x.a.a := hregs.2.1
  have hbp : s.regs.rbp.toBitVec.toNat = x.a.b := hregs.2.2.1
  have hr12 : s.regs.r12.toBitVec.toNat = x.a.d := hregs.2.2.2.1
  have h14 : s.regs.r14 = t.regs.r14 := hregs.2.2.2.2.1
  have h15 : s.regs.r15 = t.regs.r15 := hregs.2.2.2.2.2.1
  have hdf : s.df = false := hregs.2.2.2.2.2.2.1
  have hkept : Kept t s := hregs.2.2.2.2.2.2.2.1
  have hal : s.regs.rsp.toBitVec.toNat % 16 = 0 := hregs.2.2.2.2.2.2.2.2
  have hrlt := t.regs.rsp.toBitVec.isLt
  obtain ⟨hS, hB, ⟨-, -, -, hla, hlb⟩, hrep0, hφn, hφt, hlim, -⟩ := hst.1
  obtain ⟨hacc0, -, harea⟩ := hst.2.1
  have hroom : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat := hst.2.2.2.2.2.2.2
  have h48 : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hroom; lia
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hsr0, hsw0⟩ := harea.guard (slack := 40) (by lia)
  have hsr : RdOK s.regs.rsp.toBitVec 48 := by rw [hsp]; exact hsr0
  have hsw : WrOK s.regs.rsp.toBitVec 48 := by rw [hsp]; exact hsw0
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  obtain ⟨ty, bd, rfl⟩ : ∃ ty bd, vb = .lam ty bd := by cases vb <;> simp [tagOf] at htb ⊢
  obtain ⟨hlty, hlbd, hty32, hbd32, hw1⟩ := viewE_lam hrep0.1 hvb
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep0.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep0.1.wf
  have hspanb : x.a.b + 3 ≤ x.x.img.us.length := viewE_span hrep0.1 hvb
  have hBacc : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15']; exact hacc0.1.2.1
  have hBrd : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hBacc
  have hbpl1 : s.regs.rbp.toBitVec.toNat + 1 < x.x.img.us.length := by
    rw [hbp]; exact Nat.lt_of_lt_of_le (by lia) hspanb
  have hbpl2 : s.regs.rbp.toBitVec.toNat + 2 < x.x.img.us.length := by
    rw [hbp]; exact Nat.lt_of_lt_of_le (by lia) hspanb
  refine X86WP.Loop.region_enter_at (b := ConLecheX86.F2.Prove.F7.DefeqStuck.b9) (l := "defeq_stuck__lam_b")
    (M := SepProp.Satisfies (DsMem V x R ra t s.regs.rsp.toBitVec x.x x.φ w0))
    hb9 (X86WP.Loop.label_head hb9 rfl) (X86WP.Loop.fall_key _ _) hm0 ?_
  simp only [DsMem, KCells, StoreCells2]
  rw [← h15', ← h14']
  xrun hk
  xcallK2 hec with (ConLecheX86.F2.Prove.F7.KArgs.next V x x.x x.σ x.φ (⟨ty, bd, x.a.a, x.a.d⟩ : EtaArgs)) (frame := F1)
  case hmem =>
    simp only [KAt, emp_sepConj, KCells, StoreCells2]
    rw [← h15', ← h14']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    refine ⟨?_, ?_, zx32 hbx ha32, hr12, hlty, hlbd, hla⟩
    · rw [hbp]; exact unit_val hw1.1 hty32
    · rw [hbp]; exact unit_val hw1.2 hbd32
  case hrep => exact hrep0
  case hn => exact hφn
  case htop => exact hφt
  case hlo => exact hlim
  case hneed =>
    show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
    lia
  case hacc => exact hacc0
  case hxacc => trivial
  case harea =>
    have hbel := harea.below (n := 48) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hbel
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept
      (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hrun1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    xrun hk
    ·
      have hbb : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
      have hv := resB_true (r := s1.regs.rax.toBitVec) hres1 hbb
      subst hv
      xcut (Cut.tr σ1 x1 φ1)
      case pre =>
        exact ⟨⟨hsp, hbx, hbp, hr12, h14, h15, rfl, hkept, hal⟩,
          ⟨hst.1, hst.2.1, hrep1, hgeo1, hext1, hφ1, hext1_pk, hroom⟩,
          (ds_lam_b hva hna hvb).trans (RM.ite_true hrun1)⟩
      case mem =>
        refine ⟨w0, ?_⟩
        simp only [DsMem]
        simp only [KAt, emp_sepConj] at hm
        xsep hm
      case meas => exact (by decide : (5 : Nat) < 20)
    have hbb : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
    have hv := resB_false (r := s1.regs.rax.toBitVec) hres1 hbb
    subst hv
    refine X86WP.Loop.nil_exit (X86WP.Loop.label_head hb10 rfl) ?_
    xcut (Cut.irrel σ1 x1 φ1)
    case pre =>
      refine ⟨⟨hsp, hbx, hbp, hr12, h14, h15, rfl, hkept, hal⟩,
        ⟨hst.1, hst.2.1, hrep1, hgeo1, hext1, hφ1, hext1_pk, hroom⟩, ?_⟩
      intro v σ' h
      exact ((ds_lam_b hva hna hvb).trans (RM.ite_false hrun1)).trans h
    case mem =>
      refine ⟨w0, ?_⟩
      simp only [DsMem]
      simp only [KAt, emp_sepConj] at hm
      xsep hm
    case meas => exact (by decide : (10 : Nat) < 20)

set_option maxHeartbeats 1000000 in
/-- **`defeq_stuck__fvar`** (model arm 5): below `2^29` the two numbers compared, from there on the two nodes; no call. -/
theorem r_fvar {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) (n : Nat)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (va vb : NodeE) :
    (cuts V K n x R ra t).Region ((armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t) (.fvar va vb) := by
  have hb4 : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b4
      (k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1).length) :=
    X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left
      (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
        (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left hk)))))))))
  intro s hpre m hmem
  obtain ⟨⟨hregs, hst, hva, hvb⟩, hta, htb, hrcx⟩ := hpre
  obtain ⟨w0, hm0⟩ := hmem
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := hregs.1
  have hbx : s.regs.rbx.toBitVec.toNat = x.a.a := hregs.2.1
  have hbp : s.regs.rbp.toBitVec.toNat = x.a.b := hregs.2.2.1
  have hr12 : s.regs.r12.toBitVec.toNat = x.a.d := hregs.2.2.2.1
  have h14 : s.regs.r14 = t.regs.r14 := hregs.2.2.2.2.1
  have h15 : s.regs.r15 = t.regs.r15 := hregs.2.2.2.2.2.1
  have hdf : s.df = false := hregs.2.2.2.2.2.2.1
  have hkept : Kept t s := hregs.2.2.2.2.2.2.2.1
  have hal : s.regs.rsp.toBitVec.toNat % 16 = 0 := hregs.2.2.2.2.2.2.2.2
  have hrlt := t.regs.rsp.toBitVec.isLt
  obtain ⟨hS, hB, ⟨-, -, -, hla, hlb⟩, hrep0, hφn, hφt, hlim, -⟩ := hst.1
  obtain ⟨hacc0, -, harea⟩ := hst.2.1
  have hroom : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat := hst.2.2.2.2.2.2.2
  have h48 : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hroom; lia
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hsr0, hsw0⟩ := harea.guard (slack := 40) (by lia)
  have hsr : RdOK s.regs.rsp.toBitVec 48 := by rw [hsp]; exact hsr0
  have hsw : WrOK s.regs.rsp.toBitVec 48 := by rw [hsp]; exact hsw0
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  obtain ⟨i, ti, rfl⟩ : ∃ i ti, va = .fvar i ti := by cases va <;> simp [tagOf] at hta ⊢
  obtain ⟨hi32, hti32, hw1a⟩ := viewE_fvar hrep0.1 hva
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep0.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep0.1.wf
  have hspana : x.a.a + 3 ≤ x.x.img.us.length := viewE_span hrep0.1 hva
  have hspanb : x.a.b + 3 ≤ x.x.img.us.length := viewE_span hrep0.1 hvb
  have hBacc : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15']; exact hacc0.1.2.1
  have hBrd : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hBacc
  have hbxl2 : s.regs.rbx.toBitVec.toNat + 2 < x.x.img.us.length := by
    rw [hbx]; exact Nat.lt_of_lt_of_le (by lia) hspana
  have hbpl2 : s.regs.rbp.toBitVec.toNat + 2 < x.x.img.us.length := by
    rw [hbp]; exact Nat.lt_of_lt_of_le (by lia) hspanb
  have hin : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = i := by
    rw [hbx]; exact unit_val hw1a.1 hi32
  refine X86WP.Loop.region_enter_at (b := ConLecheX86.F2.Prove.F7.DefeqStuck.b4) (l := "defeq_stuck__fvar")
    (M := SepProp.Satisfies (DsMem V x R ra t s.regs.rsp.toBitVec x.x x.φ w0))
    hb4 (X86WP.Loop.label_head hb4 rfl) (X86WP.Loop.fall_key _ _) hm0 ?_
  simp only [DsMem, KCells, StoreCells2]
  rw [← h15', ← h14']
  xrun hk
  ·
    have hbb : (BitVec.setWidth 32 s.regs.rcx.toBitVec == 2#32) = false := by assumption
    have hne2 : tagOf (Node.e vb) ≠ 2 := tag_ne hrcx (by lia) hbb
    xcut (Cut.irrel x.σ x.x x.φ)
    case pre =>
      refine ⟨hregs, hst, ?_⟩
      intro v σ' h
      exact (ds_fvar_other hva hvb hne2 htb).trans h
    case mem =>
      refine ⟨w0, ?_⟩
      simp only [DsMem, KCells, StoreCells2]
      rw [← h15', ← h14']
      xsep hm
    case meas => exact (by decide : (10 : Nat) < 20)
  ·
    have hc2 : BitVec.setWidth 32 s.regs.rcx.toBitVec = 2#32 := by assumption
    have ht2 : tagOf (Node.e vb) = 2 :=
      tag_eq hrcx (by have := tagOf_lt vb; lia) (by lia) hc2
    obtain ⟨j, tj, rfl⟩ : ∃ j tj, vb = .fvar j tj := by cases vb <;> simp [tagOf] at ht2 ⊢
    have hlow : i < 2 ^ 29 := by
      have h0 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).ult 536870912#64 = true := by assumption
      simp only [BitVec.ult, decide_eq_true_eq, hin, BitVec.toNat_ofNat] at h0
      lia
    obtain ⟨hj32, htj32, hw1b⟩ := viewE_fvar hrep0.1 hvb
    have heq : x.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 =
        x.x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32 := by
      assumption
    rw [hbx, hbp] at heq
    xcut (Cut.tr x.σ x.x x.φ)
    case pre =>
      exact ⟨hregs, hst, ds_fvar_eq hva hvb ((sameVar_low hlow).trans (beq_iff_eq.mpr (sc_unit_inj hw1a.1 hw1b.1 hi32 hj32 heq)))⟩
    case mem =>
      refine ⟨w0, ?_⟩
      simp only [DsMem, KCells, StoreCells2]
      rw [← h15', ← h14']
      xsep hm
    case meas => exact (by decide : (5 : Nat) < 20)
  ·
    have hc2 : BitVec.setWidth 32 s.regs.rcx.toBitVec = 2#32 := by assumption
    have ht2 : tagOf (Node.e vb) = 2 :=
      tag_eq hrcx (by have := tagOf_lt vb; lia) (by lia) hc2
    obtain ⟨j, tj, rfl⟩ : ∃ j tj, vb = .fvar j tj := by cases vb <;> simp [tagOf] at ht2 ⊢
    have hlow : i < 2 ^ 29 := by
      have h0 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).ult 536870912#64 = true := by assumption
      simp only [BitVec.ult, decide_eq_true_eq, hin, BitVec.toNat_ofNat] at h0
      lia
    obtain ⟨hj32, htj32, hw1b⟩ := viewE_fvar hrep0.1 hvb
    have hne : (x.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 ==
        x.x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32) = false := by assumption
    rw [hbx, hbp] at hne
    xcut (Cut.irrel x.σ x.x x.φ)
    case pre =>
      refine ⟨hregs, hst, ?_⟩
      intro v σ' h
      exact (ds_fvar_ne hva hvb ((sameVar_low hlow).trans (beq_eq_false_iff_ne.mpr (sc_unit_ne hw1a.1 hw1b.1 hne)))).trans h
    case mem =>
      refine ⟨w0, ?_⟩
      simp only [DsMem, KCells, StoreCells2]
      rw [← h15', ← h14']
      xsep hm
    case meas => exact (by decide : (10 : Nat) < 20)
  ·
    have hc2 : BitVec.setWidth 32 s.regs.rcx.toBitVec = 2#32 := by assumption
    have ht2 : tagOf (Node.e vb) = 2 :=
      tag_eq hrcx (by have := tagOf_lt vb; lia) (by lia) hc2
    obtain ⟨j, tj, rfl⟩ : ∃ j tj, vb = .fvar j tj := by cases vb <;> simp [tagOf] at ht2 ⊢
    have hnam : ¬ i < 2 ^ 29 := by
      have h0 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).ult 536870912#64 = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, hin, BitVec.toNat_ofNat] at h0
      lia
    have heq : BitVec.setWidth 32 s.regs.rbx.toBitVec = BitVec.setWidth 32 s.regs.rbp.toBitVec := by assumption
    have hab : x.a.a = x.a.b := by
      have h0 := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_setWidth, hbx, hbp] at h0
      rwa [Nat.mod_eq_of_lt ha32, Nat.mod_eq_of_lt hb32] at h0
    xcut (Cut.tr x.σ x.x x.φ)
    case pre => exact ⟨hregs, hst, ds_fvar_eq hva hvb ((sameVar_named hnam).trans (beq_iff_eq.mpr hab))⟩
    case mem =>
      refine ⟨w0, ?_⟩
      simp only [DsMem, KCells, StoreCells2]
      rw [← h15', ← h14']
      xsep hm
    case meas => exact (by decide : (5 : Nat) < 20)
  ·
    have hc2 : BitVec.setWidth 32 s.regs.rcx.toBitVec = 2#32 := by assumption
    have ht2 : tagOf (Node.e vb) = 2 :=
      tag_eq hrcx (by have := tagOf_lt vb; lia) (by lia) hc2
    obtain ⟨j, tj, rfl⟩ : ∃ j tj, vb = .fvar j tj := by cases vb <;> simp [tagOf] at ht2 ⊢
    have hnam : ¬ i < 2 ^ 29 := by
      have h0 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).ult 536870912#64 = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, hin, BitVec.toNat_ofNat] at h0
      lia
    have hne : (BitVec.setWidth 32 s.regs.rbx.toBitVec == BitVec.setWidth 32 s.regs.rbp.toBitVec) = false := by assumption
    have hab : ¬ x.a.a = x.a.b := fun h0 => by
      have h1 : BitVec.setWidth 32 s.regs.rbx.toBitVec = BitVec.setWidth 32 s.regs.rbp.toBitVec := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, hbx, hbp, h0]
      rw [h1, beq_self_eq_true] at hne; exact nomatch hne
    xcut (Cut.irrel x.σ x.x x.φ)
    case pre =>
      refine ⟨hregs, hst, ?_⟩
      intro v σ' h
      exact (ds_fvar_ne hva hvb ((sameVar_named hnam).trans (beq_eq_false_iff_ne.mpr hab))).trans h
    case mem =>
      refine ⟨w0, ?_⟩
      simp only [DsMem, KCells, StoreCells2]
      rw [← h15', ← h14']
      xsep hm
    case meas => exact (by decide : (10 : Nat) < 20)

end Regions

end ConLecheX86.F2.Prove.F7.DefeqStuck
