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

section Place

variable [XHost]

theorem b5_at {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) :
    XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b5 (k + b0.length + b1.length + b4.length + b4a.length) := by
  have h : XInfixAt (b0 ++ b1 ++ b4 ++ b4a ++ b5 ++ (b6o ++ b6p ++ b6 ++ b6a ++ b6k ++ b6b ++ b6m) ++ (b7 ++ b7f ++ b7g ++ b7h ++ b7i ++ b7j) ++ b8 ++ b9 ++ (b10 ++ b10o) ++ b11 ++ b12) k := hk
  exact X86WP.Loop.infix_right_at
    (infix_append_left (infix_append_left (infix_append_left (infix_append_left
      (infix_append_left (infix_append_left (infix_append_left h)))))))
    (X86WP.Loop.len_app_at (X86WP.Loop.len_app_at (X86WP.Loop.len_app_at (X86WP.Loop.fall_key b0 k) (X86WP.Loop.fall_key b1 _))
      (X86WP.Loop.fall_key b4 _)) (X86WP.Loop.fall_key b4a _))

end Place

/-- A const node `const nm us`: the level list decodes (what `lvl_equiv_list` asks of its arguments), both
handles are below `2^32` (so `movl` keeps them), and units `h+2`, `h+3` of the node hold `nm` and `us`
(`FieldsOK2`: `u64At us (h+2) = pack nm us`). -/
theorem viewE_const {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h nm us : Handle}
    (hv : st.viewE? h = some (.const nm us)) :
    (st.decodeLs us).isSome ∧ nm < 2 ^ 32 ∧ us < 2 ^ 32 ∧
      img.us.getD (h + 2) 0 = BitVec.ofNat 32 nm ∧ img.us.getD (h + 3) 0 = BitVec.ofNat 32 us := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
  rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hd
  have hN : (st.decodeN nm).isSome ∧ (st.decodeLs us).isSome := by
    simp only [opt2] at hd
    split at hd
    · exact ⟨by simp_all, by simp_all⟩
    · exact absurd hd (by simp)
  have hus32 : us < 2 ^ 32 := by
    obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp hN.2
    obtain ⟨hs, hvls, -, -⟩ := ConLecheX86.Link.decodeLs_inv hls
    exact (handle_bounds hok.wf (ConLecheX86.Link.node?_of_viewLs hvls)).2
  have hnm32 : nm < 2 ^ 32 := by
    obtain ⟨nn, hnn⟩ := Option.isSome_iff_exists.mp hN.1
    have hinv := ConLecheX86.Link.decodeN_inv hnn
    have hw : ∃ w, st.viewN? nm = some w := by
      cases nn with
      | anonymous => exact ⟨_, hinv⟩
      | str _ _ => obtain ⟨_, _, hv', -⟩ := hinv; exact ⟨_, hv'⟩
      | num _ _ => obtain ⟨_, hv', -⟩ := hinv; exact ⟨_, hv'⟩
    obtain ⟨w, hw⟩ := hw
    exact (handle_bounds hok.wf (ConLecheX86.Link.node?_of_viewN hw)).2
  obtain ⟨ent, he, hnode⟩ := viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hnode] at hf
  have hf' : u64At img.us (h + 2) = pack nm us := hf
  have hnm' : (nm : Nat) < 2 ^ 32 := hnm32
  have hus' : (us : Nat) < 2 ^ 32 := hus32
  simp only [handle_eq] at hnm' hus'
  exact ⟨hN.2, hnm32, hus32, u64At_pack hf' hnm' hus'⟩

/-- A const node spans 8 units, so its units `h+2`, `h+3` lie inside the arena. -/
theorem span_const {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h nm us : Handle}
    (hv : st.viewE? h = some (.const nm us)) : h + 8 ≤ img.us.length :=
  (live_facts2 hok hv).2.2.2.1

/-! ## The model's `defeqStuckH` at this arm -/

theorem viewE_run {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    viewE h σ = .ok (v, σ) := by
  show (match σ.store.viewE? h with | some v => (pure v : RM NodeE) | none => throw Stop.exhausted) σ = _
  rw [hv]; rfl

section Model

variable {eager : Bool} {kn : KnotH} {fe : EnvV} {d : Nat} {a b : Handle} {σ σ' : RState}

/-- `a` a constant, `b` neither a constant (arm 6) nor a λ (arm 9): the model takes the last arm,
`stuckIrrelH`. -/
theorem ds_other {na usa : Handle} {vb : NodeE}
    (hva : σ.store.viewE? a = some (.const na usa)) (hvb : σ.store.viewE? b = some vb)
    (h4 : tagOf (.e vb) ≠ 4) (h6 : tagOf (.e vb) ≠ 6) :
    M3c.defeqStuckHF2 eager kn fe d a b σ = M3c.stuckIrrelHF2 eager kn fe d a b σ := by
  show (viewE a >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run hva)]
  show (viewE b >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run hvb)]
  cases vb <;> first | rfl | exact absurd rfl h4 | exact absurd rfl h6

/-- Arm 6 with different names: `stuckIrrelH`. -/
theorem ds_name_ne {na nb usa usb : Handle}
    (hva : σ.store.viewE? a = some (.const na usa)) (hvb : σ.store.viewE? b = some (.const nb usb))
    (hne : na ≠ nb) :
    M3c.defeqStuckHF2 eager kn fe d a b σ = M3c.stuckIrrelHF2 eager kn fe d a b σ := by
  show (viewE a >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run hva)]
  show (viewE b >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run hvb)]
  simp only [if_neg hne]

/-- Arm 6, the same name, the level lists equivalent: `true`. -/
theorem ds_true {nm usa usb : Handle}
    (hva : σ.store.viewE? a = some (.const nm usa)) (hvb : σ.store.viewE? b = some (.const nm usb))
    (hq : M3c.isEquivLsHF2 usa usb σ = .ok (some true, σ')) :
    M3c.defeqStuckHF2 eager kn fe d a b σ = .ok (true, σ') := by
  show (viewE a >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run hva)]
  show (viewE b >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run hvb)]
  dsimp only
  rw [if_pos (rfl : nm = nm), RM.bind_ok hq]
  rfl

/-- Arm 6, the same name, the level lists not equivalent: `stuckIrrelH` on the state the call reached. -/
theorem ds_false {nm usa usb : Handle}
    (hva : σ.store.viewE? a = some (.const nm usa)) (hvb : σ.store.viewE? b = some (.const nm usb))
    (hq : M3c.isEquivLsHF2 usa usb σ = .ok (some false, σ')) :
    M3c.defeqStuckHF2 eager kn fe d a b σ = M3c.stuckIrrelHF2 eager kn fe d a b σ' := by
  show (viewE a >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run hva)]
  show (viewE b >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run hvb)]
  dsimp only
  rw [if_pos (rfl : nm = nm), RM.bind_ok hq]
  rfl

end Model

/-! ## The tag byte of `b` in `ecx`, and the answer code in `eax` -/

/-- A const node from the tag byte. -/
theorem tag_const {v : NodeE} (h : tagOf (.e v) = 4) : ∃ nm us, v = .const nm us := by
  cases v <;> first | exact ⟨_, _, rfl⟩ | simp [tagOf] at h

/-- Every expression tag is a small number (so a u32 compare decides it). -/
theorem tagOfE_lt (v : NodeE) : tagOf (.e v) < 32 := by cases v <;> simp [tagOf]

/-- `cmpl $4, %ecx` falling through: `b` is a constant. -/
theorem tag_const_of_rcx {v : NodeE} {r : BitVec 64} (hcx : r.toNat = tagOf (.e v))
    (h4 : BitVec.setWidth 32 r = 4#32) : ∃ nm us, v = .const nm us := by
  refine tag_const ?_
  have h' := congrArg BitVec.toNat h4
  rw [BitVec.toNat_setWidth, hcx] at h'
  have hlt := tagOfE_lt v
  simp only [BitVec.toNat_ofNat] at h'
  lia

/-- `cmpl $4, %ecx` taken: `b` is not a constant. -/
theorem tag_ne_const_of_rcx {v : NodeE} {r : BitVec 64} (hcx : r.toNat = tagOf (.e v))
    (h4 : (BitVec.setWidth 32 r == 4#32) = false) : tagOf (.e v) ≠ 4 := by
  intro he
  have he' : BitVec.setWidth 32 r = 4#32 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hcx, he]; rfl)
  rw [he'] at h4
  exact absurd h4 (by decide)

theorem rax_oc {r : BitVec 64} {ob : Option Bool}
    (h : r.toNat = ConLecheX86.Prove.Lvl.LvlC.ocode ob)
    (hb : (BitVec.setWidth 32 r == 2#32) = false) : ∃ c, ob = some c ∧ r.toNat = c.toNat := by
  cases ob with
  | none =>
    have h2 : BitVec.setWidth 32 r = 2#32 :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, h]; rfl)
    rw [h2] at hb
    exact absurd hb (by decide)
  | some c => exact ⟨c, rfl, by cases c <;> exact h⟩

/-- Two words that `cmpl` found different. -/
theorem beq_false_ne {w : Nat} {u v : BitVec w} (h : (u == v) = false) : u ≠ v := by
  intro he; subst he; simp at h

/-- A unit read as the stepper writes it (`0#32` as the default), from `FieldsOK2`'s form. -/
theorem cn_unit_rd {us : List (BitVec 32)} {j a : Nat} (h : us.getD j 0 = BitVec.ofNat 32 a) :
    us.getD j 0#32 = BitVec.ofNat 32 a := h

/-- The give-up memory: every part but the caller's frame goes into `anyHeap`. -/
syntax "xanyR " term : tactic
macro_rules
  | `(tactic| xanyR $h) =>
    `(tactic| (have hxany := any_frame $h; (repeat replace hxany := any_absorb hxany); exact hxany))

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 1000000 in
theorem r_const {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) (n : Nat)
    (hle : (ConLecheX86.F2.Prove.Lvl.Equiv.equivListK V n).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (va vb : NodeE) :
    (cuts V K n x R ra t).Region ((armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t) (.const va vb) := by
  intro s hpre m hmem
  obtain ⟨⟨hregs, hst, hva, hvb⟩, hta, htb, hcx⟩ := hpre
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
  obtain ⟨hS, hB, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep0, hφn, hφt, hlim, -⟩ := hst.1
  obtain ⟨hacc0, -, harea⟩ := hst.2.1
  have hroom : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat := hst.2.2.2.2.2.2.2
  have hrlt := t.regs.rsp.toBitVec.isLt
  have h144 : x.lo.toNat + 144 ≤ t.regs.rsp.toBitVec.toNat := by
    have h := hroom; unfold cStackSlack at h; lia
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  obtain ⟨na, usa, rfl⟩ := tag_const hta
  obtain ⟨hdsa, hna32, husa32, hwna, hwusa⟩ := viewE_const hrep0.1 hva
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep0.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep0.1.wf
  have hwa : x.a.a + 3 ≤ x.x.img.us.length := viewE_span hrep0.1 hva
  have hwb : x.a.b + 3 ≤ x.x.img.us.length := viewE_span hrep0.1 hvb
  have hBw : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15s]; exact hacc0.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hBw
  have hwa8 : x.a.a + 8 ≤ x.x.img.us.length := span_const hrep0.1 hva
  simp only [handle_eq] at ha32 hb32 hwa hwb hbx hbp hwa8
  have hbxl2 : s.regs.rbx.toBitVec.toNat + 2 < x.x.img.us.length := by lia
  have hbxl3 : s.regs.rbx.toBitVec.toNat + 3 < x.x.img.us.length := by lia
  have hbpl2 : s.regs.rbp.toBitVec.toNat + 2 < x.x.img.us.length := by lia
  have hwusa' : (BitVec.setWidth 64
      (x.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = usa := by
    rw [hbx]; exact unit_val hwusa husa32
  have hneed' : x.lo.toNat + ConLecheX86.Prove.Lvl.Equiv.sigEqL.need + 8 ≤
      s.regs.rsp.toBitVec.toNat := by
    show x.lo.toNat + 96 + 8 ≤ _
    lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have hbel := harea.below (n := 48) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hbel
  simp only [DsMem, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell] at hm0
  rw [← h14s, ← h15s] at hm0
  refine X86WP.Loop.region_enter_at (b5_at hk) (X86WP.Loop.label_head (b5_at hk) rfl)
    (X86WP.Loop.fall_key b5 _) hm0 ?_
  xnorm_at hm0
  xrun hk
  all_goals first
    |
      (have hne4 : (BitVec.setWidth 32 s.regs.rcx.toBitVec == 4#32) = false := by assumption
       xcut (Cut.irrel x.σ x.x x.φ)
       case pre =>
         exact ⟨hregs, hst, fun v σ' h =>
           (ds_other hva hvb (tag_ne_const_of_rcx hcx hne4) htb).trans h⟩
       case mem =>
         refine ⟨w0, ?_⟩
         simp only [DsMem, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
         rw [← h14s, ← h15s]
         xsep hm
       case meas => exact (by decide : (10 : Nat) < 20))
    |
      (rename_i hnen
       have hbne := beq_false_ne hnen
       rw [hbx, hbp] at hbne
       have heq4 : BitVec.setWidth 32 s.regs.rcx.toBitVec = 4#32 := by assumption
       obtain ⟨nb, usb, rfl⟩ := tag_const_of_rcx hcx heq4
       obtain ⟨hdsb, hnb32, husb32, hwnb, hwusb⟩ := viewE_const hrep0.1 hvb
       have hne : na ≠ nb := fun he =>
         hbne (by rw [cn_unit_rd hwna, cn_unit_rd hwnb, he])
       xcut (Cut.irrel x.σ x.x x.φ)
       case pre =>
         exact ⟨hregs, hst, fun v σ' h => (ds_name_ne hva hvb hne).trans h⟩
       case mem =>
         refine ⟨w0, ?_⟩
         simp only [DsMem, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
         rw [← h14s, ← h15s]
         xsep hm
       case meas => exact (by decide : (10 : Nat) < 20))
    |
      (have heq4 : BitVec.setWidth 32 s.regs.rcx.toBitVec = 4#32 := by assumption
       obtain ⟨nb, usb, rfl⟩ := tag_const_of_rcx hcx heq4
       obtain ⟨hdsb, hnb32, husb32, hwnb, hwusb⟩ := viewE_const hrep0.1 hvb
       have hwusb' : (BitVec.setWidth 64
           (x.x.img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat = usb := by
         rw [hbp]; exact unit_val hwusb husb32
       have hnab : na = nb := by
         have he : x.x.img.us.getD (x.a.a + 2) 0#32 = x.x.img.us.getD (x.a.b + 2) 0#32 := by
           rw [← hbx, ← hbp]; assumption
         rw [cn_unit_rd hwna, cn_unit_rd hwnb] at he
         have h' := congrArg BitVec.toNat he
         rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hna32, Nat.mod_eq_of_lt hnb32] at h'
         exact h'
       subst hnab
       have hwb8 : x.a.b + 8 ≤ x.x.img.us.length := span_const hrep0.1 hvb
       simp only [handle_eq] at hwb8
       have hbpl3 : s.regs.rbp.toBitVec.toNat + 3 < x.x.img.us.length := by lia
       xrun hk
       xcallK2 hle with (ConLecheX86.F2.Prove.F7.KArgs.next V x x.x x.σ x.φ
         (⟨usa, usb⟩ : ConLecheX86.Prove.Lvl.Equiv.HH)) (frame := F1)
       case hmem =>
         simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2,
           ConLecheX86.Prove.Lvl.Equiv.sigEqL, emp_sepConj]
         rw [← h14s, ← h15s]
         xent
       case h14 => exact h14s
       case h15 => exact h15s
       case hregs =>
         exact ⟨hwusa', hwusb', husa32, husb32, hdsa, hdsb⟩
       case hrep => exact hrep0
       case hn => exact hφn
       case htop => exact hφt
       case hlo => exact hlim
       case hneed => exact hneed'
       case hacc => exact hacc0
       case hxacc => trivial
       case harea => exact harea'
       case hal => exact hal
       case hdf => first | rfl | exact hdf
       case hend =>
         intro ra' a' s' hg' hm'
         exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xanyR hm')))
       case hret =>
         intro s1 ob σ1 x1 φ1 hrun1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
         simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell,
           ConLecheX86.Prove.Lvl.Equiv.sigEqL, emp_sepConj]
         have hG : KGeom V x.x x1 := hgeo1
         have hX : x.σ.store.Ext σ1.store := hext1
         have hX_pk := hext1_pk
         have hΦ : φ1 ≤ x.φ := hφ1
         have hoc : s1.regs.rax.toBitVec.toNat = ConLecheX86.Prove.Lvl.LvlC.ocode ob := hres1
         xrun hk
         all_goals first
           |
             (xend
              exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.decline h14 h15
                (by first | rfl | exact hdf) hkept (by xanyR hm))
           | (obtain ⟨c, rfl, hrax1⟩ := rax_oc hoc (by assumption)
              xrun hk
              all_goals first
                |
                  (have hc : c = true := resB_true hrax1 (by assumption)
                   subst hc
                   xcut (Cut.tr σ1 x1 φ1)
                   case pre =>
                     exact ⟨⟨hsp, hbx, hbp, hr12, h14, h15, by first | rfl | exact hdf, hkept, hal⟩,
                       ⟨hst.1, hst.2.1, hrep1, hG, hX, hΦ, hX_pk, hroom⟩, ds_true hva hvb hrun1⟩
                   case mem =>
                     refine ⟨w0, ?_⟩
                     simp only [DsMem, KnotWords, LimitCell, FuelCell, TowerCell]
                     xsep hm
                   case meas => exact (by decide : (5 : Nat) < 20))
                |
                  (have hc : c = false := resB_false hrax1 (by assumption)
                   subst hc
                   xcut (Cut.irrel σ1 x1 φ1)
                   case pre =>
                     exact ⟨⟨hsp, hbx, hbp, hr12, h14, h15, by first | rfl | exact hdf, hkept, hal⟩,
                       ⟨hst.1, hst.2.1, hrep1, hG, hX, hΦ, hX_pk, hroom⟩,
                       fun v σ' h => (ds_false hva hvb hrun1).trans h⟩
                   case mem =>
                     refine ⟨w0, ?_⟩
                     simp only [DsMem, KnotWords, LimitCell, FuelCell, TowerCell]
                     xsep hm
                   case meas => exact (by decide : (10 : Nat) < 20))))

end ConLecheX86.F2.Prove.F7.DefeqStuck
