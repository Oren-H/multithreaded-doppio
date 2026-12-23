import ConLecheX86.F2.Prove.F7.ProjFieldOf
import ConLecheX86.F2.Prove.F7.ProjFieldCode
import ConLecheX86.F2.Prove.F7.PairMeets2
import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.Hand.Prove.F7.DefeqLazyCuts
import ConLecheX86.Hand.Prove.F7.ProjLazyLemmas
import ConLecheX86.Prove.F7.UnfoldDefBase
import ConLecheX86.Prove.F7.WcR3Aux

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjFieldHead
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (kc_split peel8)

/-! ## The model's ends -/

section Model

variable {fe : EnvV} {f h c us : Nat} {σ : RState}

open ConLecheX86.F2.Prove.F7.ProjFieldOf (run_appFn run_view run_findC)

/-- The head is no constant. -/
theorem def_other {v : NodeE} (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some v) (hne : tagOf (.e v) ≠ 4) :
    projFieldDefH fe f σ = .ok (false, σ) := by
  unfold projFieldDefH
  rw [RM.bind_ok (run_appFn hh), RM.bind_ok (run_view hv)]
  cases v with
  | const c us => exact absurd rfl hne
  | _ => rfl

/-- The head's name has no declaration number. -/
theorem def_w0 (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some (.const c us)) (h0 : σ.store.declOf c = 0) :
    projFieldDefH fe f σ = .ok (false, σ) := by
  unfold projFieldDefH
  rw [RM.bind_ok (run_appFn hh), RM.bind_ok (run_view hv)]
  dsimp only
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl, ite_eq_left h0]
  rfl

/-- The head's constant is no definition. -/
theorem def_nodef (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some (.const c us)) (h0 : σ.store.declOf c ≠ 0)
    (hf : ∀ cv a b, fe.findV σ.store c ≠ some (.defnInfo cv a b)) : projFieldDefH fe f σ = .ok (false, σ) := by
  unfold projFieldDefH
  rw [RM.bind_ok (run_appFn hh), RM.bind_ok (run_view hv)]
  dsimp only
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl, ite_eq_right h0, RM.bind_ok run_findC]
  cases hc : fe.findV σ.store c with
  | none => rfl
  | some ci =>
    cases ci with
    | defnInfo cv a b => exact absurd hc (hf cv a b)
    | _ => rfl

/-- The head is a definition of the table. -/
theorem def_yes {cv : CValH} {a : Handle} {b : ConLeche.ReducibilityHint} (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some (.const c us))
    (h0 : σ.store.declOf c ≠ 0) (hf : fe.findV σ.store c = some (.defnInfo cv a b)) : projFieldDefH fe f σ = .ok (true, σ) := by
  unfold projFieldDefH
  rw [RM.bind_ok (run_appFn hh), RM.bind_ok (run_view hv)]
  dsimp only
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl, ite_eq_right h0, RM.bind_ok run_findC, hf]
  rfl

/-- The question reads only. -/
theorem def_state {v : NodeE} {r : Bool} {σ' : RState} (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some v)
    (hr : projFieldDefH fe f σ = .ok (r, σ')) : σ' = σ := by
  by_cases h4 : tagOf (.e v) = 4
  · obtain ⟨c, us, rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_const_tag h4
    by_cases h0 : σ.store.declOf c = 0
    · rw [def_w0 hh hv h0] at hr; cases hr; rfl
    · by_cases hf : ∃ cv a b, fe.findV σ.store c = some (.defnInfo cv a b)
      · obtain ⟨cv, a, b, hf⟩ := hf
        rw [def_yes hh hv h0 hf] at hr; cases hr; rfl
      · rw [def_nodef hh hv h0 (fun cv a b h => hf ⟨cv, a, b, h⟩)] at hr; cases hr; rfl
  · rw [def_other hh hv h4] at hr; cases hr; rfl

end Model

/-! ## The contract and the cut table -/

/-- The argument of `proj_field_def`: the structure. -/
structure HeadA where
  f : Handle

/-- Its register; a live expression. -/
def HeadA.regs (σ : RState) (x : HeadA) (t : MachineData) : Prop := t.regs.rdi.toBitVec.toNat = x.f ∧ LiveE σ.store x.f

/-- The cuts; the state is the call's; `h` is the node reached on the way to the head. -/
inductive Cut where
  | entry
  | walk (h : Nat)
  | head (h : Nat)
  | no

variable [XHost] (V : KView)

/-- **`proj_field_def` at rank `n`**: `eax` is 1 where the head is a definition of the table, else 0; nothing is written. -/
def defC (n : Nat) : Contract (KArgs V HeadA) :=
  rmC V { regs := HeadA.regs, res := resB } (fun x fe _ => projFieldDefH fe x.f) n

/-- The model of the call. -/
abbrev Mdl (x : KArgs V HeadA) : RM Bool := projFieldDefH x.fe x.a.f

/-- The call's state but for `rax`, `r11` and the flags. -/
def Pre0 (n : Nat) (x : KArgs V HeadA) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ HeadA.regs x.σ x.a s ∧ KRep V x.fe x.x x.σ ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ KAcc V x.S x.B x.x ∧ StackArea x.lo s.regs.rsp.toBitVec

/-- The memory. -/
def Mem0 (x : KArgs V HeadA) (R : SepProp) (ra : Int64) (b : BitVec 64) : SepProp :=
  (b ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- The cut table of `proj_field_def`. -/
noncomputable def cuts (n : Nat) (x : KArgs V HeadA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "proj_field_def"
    | .walk .. => "proj_field_def__walk"
    | .head .. => "proj_field_def__head"
    | .no => "proj_field_def__no"
  pre
    | .entry => fun s => Pre0 V n x t s
    | .walk h => fun s => Pre0 V n x t s ∧ s.regs.rax.toBitVec.toNat = h ∧ Red.appFnS x.σ.store x.a.f = Red.appFnS x.σ.store h ∧
        ∃ f1 a1, x.σ.store.viewE? h = some (.app f1 a1)
    | .head h => fun s => Pre0 V n x t s ∧ s.regs.rax.toBitVec.toNat = h ∧ Red.appFnS x.σ.store x.a.f = some h ∧ LiveE x.σ.store h
    | .no => fun s => Pre0 V n x t s ∧ Mdl V x x.σ = .ok (false, x.σ)
  mem := fun _ s => Satisfies (Mem0 V x R ra s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => x.a.f + 4
    | .walk h => fun _ => h + 3
    | .head _ => fun _ => 2
    | .no => fun _ => 1

/-- The return. -/
theorem ret0 {n : Nat} {x : KArgs V HeadA} {R : SepProp} {ra : Int64} {t s st : MachineData} (hp : Pre0 V n x t s) {v : Bool}
    (hM : Mdl V x x.σ = .ok (v, x.σ)) (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hm : st.dmem ⊨ Mem0 V x R ra s.regs.rsp.toBitVec) : (defC V n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  obtain ⟨hsp, -, -, -, -, -, -, -, hrep, -⟩ := hp
  refine rmC.out_ret V v x.σ x.x x.φ (by rw [hrsp, hsp]) hdf hsaved hkept
    ⟨hM, hrax, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, KPadsKept.refl _ _⟩ ?_
  rw [← hsp]
  have h2 := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion s.regs.rsp.toBitVec ra.toBitVec)) hm
  simp only [emp_sepConj]
  exact h2

/-! ## The regions -/

section Regions

set_option maxHeartbeats 4000000 in
/-- The tag test of the structure: an application is walked, another node is its own head. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V HeadA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V n x R ra t).Region ((defC V n).Outcome 0 x R ra t) .entry := by
  xenter hk
  have hp := hpre
  obtain ⟨hsp, hsv, hdf, hkept, hal, h14, h15, ⟨hdi, hlf⟩, hrep, hφn, hφt, hlim, hacc, harea⟩ := hpre
  have hok := hrep.1
  have hf32 : x.a.f < 2 ^ 32 := hlf.lt32 hok.wf
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlf
  have hsf := viewE_span hok hv
  simp only [Handle] at hf32 hsf
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hzx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.f := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; omega
  have hix : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat < x.x.img.us.length := by omega
  simp only [Mem0]
  rw [kc_split, ← h15]
  xrun hk
  ·
    rename_i hb
    rw [hzx] at hb
    have hna := ReduceNat.tag8_ne hok.arena hv hb
    xcut (.head x.a.f)
    · refine ⟨hp, hzx, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hv ?_, hlf⟩
      rintro f1 a1 rfl
      exact hna rfl
    · simp only [Mem0]; rw [kc_split, ← h15]; exact hm
    · exact Nat.lt_of_lt_of_le (by decide : 2 < 4) (Nat.le_add_left 4 _)
  ·
    rename_i hb
    rw [hzx] at hb
    have h5 := ReduceNat.tag8_eq hok.arena hv hb
    obtain ⟨f1, a1, rfl⟩ : ∃ f1 a1, v = .app f1 a1 := by cases v <;> simp [tagOf] at h5 <;> exact ⟨_, _, rfl⟩
    xcut (.walk x.a.f)
    · exact ⟨hp, hzx, rfl, f1, a1, hv⟩
    · simp only [Mem0]; rw [kc_split, ← h15]; exact hm
    · exact Nat.lt_succ_self _

set_option maxHeartbeats 4000000 in
/-- One step of the walk. -/
theorem r_walk {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V HeadA) (R : SepProp) (ra : Int64) (t : MachineData) (h : Nat) :
    (cuts V n x R ra t).Region ((defC V n).Outcome 0 x R ra t) (.walk h) := by
  xenter hk
  obtain ⟨hp, hax, hfn, f1, a1, hv⟩ := hpre
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, hal, h14, h15, -, hrep, hφn, hφt, hlim, hacc, harea⟩ := hp0
  have hok := hrep.1
  obtain ⟨-, ⟨hu1, -⟩, h1, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  have hsf := viewE_span hok hvf
  simp only [Handle] at hsf
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hax' : s.regs.rax.toBitVec.toNat + 1 < x.x.img.us.length := by omega
  have hu1' : x.x.img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 f1 := hu1
  have hfv : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32)).toNat = f1 := by
    rw [hax, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
  have hb1 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32)).toNat < x.x.img.us.length := by omega
  simp only [Mem0]
  rw [kc_split, ← h15]
  xrun hk
  ·
    rename_i hb
    rw [hfv] at hb
    have h5 := ReduceNat.tag8_eq hok.arena hvf hb
    obtain ⟨f2, a2, rfl⟩ : ∃ f2 a2, vf = .app f2 a2 := by cases vf <;> simp [tagOf] at h5 <;> exact ⟨_, _, rfl⟩
    xcut (.walk f1)
    · exact ⟨hp, hfv, by rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf], f2, a2, hvf⟩
    · simp only [Mem0]; rw [kc_split, ← h15]; exact hm
    · exact Nat.add_lt_add_right hf 3
  ·
    rename_i hb
    rw [hfv] at hb
    have hna := ReduceNat.tag8_ne hok.arena hvf hb
    xcut (.head f1)
    · refine ⟨hp, hfv, ?_, hlf⟩
      rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf ?_]
      rintro f2 a2 rfl
      exact hna rfl
    · simp only [Mem0]; rw [kc_split, ← h15]; exact hm
    · exact Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 _)

set_option maxHeartbeats 4000000 in
/-- No definition: 0. -/
theorem r_no {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V HeadA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V n x R ra t).Region ((defC V n).Outcome 0 x R ra t) .no := by
  xenter hk
  obtain ⟨hp, hM⟩ := hpre
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, hal, h14, h15, -, hrep, hφn, hφt, hlim, hacc, harea⟩ := hp0
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := (StackArea.guard (slack := 0) harea (by have := harea.1; omega)).1
    simpa using this
  simp only [Mem0]
  xrun hk
  xend
  exact ret0 V hp hM rfl hdf hsv hkept rfl hm

set_option maxHeartbeats 8000000 in
theorem r_head {k : Nat} (hk : XInfixAt code k) (W : KView) (n : Nat) (x : KArgs (KView.withEnv W) HeadA) (R : SepProp) (ra : Int64) (t : MachineData)
    (h : Nat) : (cuts (KView.withEnv W) n x R ra t).Region ((defC (KView.withEnv W) n).Outcome 0 x R ra t) (.head h) := by
  xenter hk
  obtain ⟨hp, hax, hfn, hlh⟩ := hpre
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, hal, h14, h15, ⟨hdi, hlf⟩, hrep, hφn, hφt, hlim, hacc, harea⟩ := hp0
  have hok := hrep.1
  have hwf := hok.wf
  obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hlh
  obtain ⟨-, -, hh2, hh3, -⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvh
  have hf32 : x.a.f < 2 ^ 32 := hlf.lt32 hwf
  simp only [Handle] at hf32
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hS1 : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr hacc.1.1
  have hE1 : RdOK x.x.env.eb (8 * x.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  have hb0 : s.regs.rax.toBitVec.toNat < x.x.img.us.length := by omega
  have hb2 : s.regs.rax.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  obtain ⟨P, hP⟩ : ∃ P, P = Mem0 (KView.withEnv W) x R ra s.regs.rsp.toBitVec := ⟨_, rfl⟩
  have hP2 := hP
  simp only [Mem0] at hP2
  rw [kc_split, show (KView.withEnv W).envCells x.S x.B x.x.env = ConLecheX86.Prove.Env.EnvCells x.S x.x.env from rfl] at hP2
  simp only [ConLecheX86.Prove.Env.EnvCells] at hP2
  rw [← h15, ← h14] at hP2
  rw [← hP, hP2]
  xrun hk
  ·
    rename_i hb
    rw [hax] at hb
    have hn4 := ReduceNat.tag8_ne hok.arena hvh hb
    xcut .no
    · exact ⟨hp, def_other hfn hvh hn4⟩
    · show m ⊨ Mem0 (KView.withEnv W) x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
  rename_i hb4
  rw [hax] at hb4
  have h4 := ReduceNat.tag8_eq hok.arena hvh hb4
  obtain ⟨cn, us, rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_const_tag h4
  obtain ⟨⟨vn, hvn⟩, -, hcn32, hus32, hpk⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hvh
  simp only [Handle] at hcn32 hus32
  have hcnu : x.x.img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 cn := (u64At_pack hpk hcn32 hus32).1
  have hcnv : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = cn := by
    rw [hax, hcnu]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hcn32
  have hnwl := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvn
  have hbn : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4 < x.x.img.us.length := by omega
  have hER := hrep.2.2.1.1
  have hnwv := ConLecheX86.F2.Prove.Env.nw_toNat x.x.img.us cn
  xrun hk
  ·
    rename_i hz
    rw [hcnv] at hz
    have hw : ConLecheX86.F2.Prove.Env.nw x.x.img.us cn = 0 := by rw [hnwv, hz]; rfl
    xcut .no
    · exact ⟨hp, def_w0 hfn hvh (((hER.word cn vn hvn).1).mpr hw)⟩
    · show m ⊨ Mem0 (KView.withEnv W) x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
  rename_i hnz
  rw [hcnv] at hnz ⊢
  have hw : ConLecheX86.F2.Prove.Env.nw x.x.img.us cn ≠ 0 := by rw [hnwv]; exact ConLecheX86.F2.Prove.Env.u32_ne_zero hnz
  have hd0 : x.σ.store.declOf cn ≠ 0 := fun h => hw (((hER.word cn vn hvn).1).mp h)
  obtain ⟨c, hfind, hcrec⟩ := ConLecheX86.F2.Prove.Env.findV_P hER hvn hw
  have hol := hcrec.1
  have het := hER.et_le
  have hgeo := hER.eb_geom
  have hu32 := (x.x.img.us.getD (cn + 4) 0#32).isLt
  have hob : (BitVec.setWidth 64 (x.x.img.us.getD (cn + 4) 0#32)).toNat = ConLecheX86.F2.Prove.Env.nw x.x.img.us cn := by
    rw [hnwv, BitVec.toNat_setWidth]; omega
  have hix : (BitVec.setWidth 64 (x.x.img.us.getD (cn + 4) 0#32) * 8#64).toNat / 8 = ConLecheX86.F2.Prove.Env.nw x.x.img.us cn := by
    rw [ConLecheX86.F2.Prove.Env.sw64_u32_mul8, BitVec.toNat_ofNat, hnwv]; omega
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := (StackArea.guard (slack := 0) harea (by have := harea.1; omega)).1
    simpa using this
  xrun hk
  ·
    rename_i hkd
    have hck := ConLecheX86.Prove.F7.UnfoldDef.ck_ne hob (by omega) hcrec hkd (by decide)
    xcut .no
    · refine ⟨hp, def_nodef hfn hvh hd0 ?_⟩
      intro cv a b hc
      rw [hfind] at hc
      exact hck (ConLecheX86.Prove.Env.ckOf_eq_defn.mpr ⟨cv, a, b, Option.some.inj hc⟩)
    · show m ⊨ Mem0 (KView.withEnv W) x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
  rename_i hkd
  have hck := ConLecheX86.Prove.F7.UnfoldDef.ck_eq (k := 2) hob (by omega) hcrec hkd (by decide)
  obtain ⟨cv, av, bv, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp hck
  xend
  refine ret0 (KView.withEnv W) hp (v := true) (def_yes hfn hvh hd0 hfind) rfl hdf hsv hkept rfl ?_
  rw [← hP, hP2]; exact hm

/-- **`proj_field_def` meets its contract**, whatever code calls it. -/
theorem def_meets (W : KView) {k : Nat} (hk : XInfixAt code k) (n : Nat) : (defC (KView.withEnv W) n).Meets 0 (Kraken.Labels.label! "proj_field_def") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨h14, h15, hregs, hrep, hφn, hφt, hlim, -⟩ := hargs
  obtain ⟨hka, -, harea⟩ := hacc
  refine (cuts (KView.withEnv W) n x R ra t).runs_label (fun
    | .entry => r_entry _ hk n x R ra t
    | .walk h => r_walk _ hk n x R ra t h
    | .head h => r_head hk W n x R ra t h
    | .no => r_no _ hk n x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, h14, h15, hregs, hrep, hφn, hφt, hlim, hka, harea⟩ ?_
  simp only [defC, rmC, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact hmem

end Regions

end ConLecheX86.F2.Prove.F7.ProjFieldHead
