import ConLecheX86.F2.Prove.F7.Field16.Head
import ConLecheX86.F2.Prove.F7.Field16.Ask
import ConLecheX86.F2.Prove.F7.Field16.Facts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjField16
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.ProjField
open ConLecheX86.F2.Prove.F7.DefeqLazy (kc_split)

/-- A weaker memory before the code. -/
theorem wk_mem [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P P' : SepProp} (he : P ⊢ P')
    (h : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) := fun m hm => h m (Satisfies.mono he hm)

/-! ## The model: the question for the head and the field -/

section Model

variable {k : KnotH} {fe : EnvV} {d f g h c us sn i : Nat} {σ σ' σ1 σ2 : RState} {e : Bool} {xs ys : List Handle}

/-- The question for the head is always answered, and it reads only. -/
theorem def_total {v : NodeE} (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some v) : ∃ r, projFieldDefH fe f σ = .ok (r, σ) := by
  by_cases h4 : tagOf (.e v) = 4
  · obtain ⟨c, us, rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_const_tag h4
    by_cases h0 : σ.store.declOf c = 0
    · exact ⟨_, ProjFieldHead.def_w0 hh hv h0⟩
    · by_cases hf : ∃ cv a b, fe.findV σ.store c = some (.defnInfo cv a b)
      · obtain ⟨cv, a, b, hf⟩ := hf
        exact ⟨_, ProjFieldHead.def_yes hh hv h0 hf⟩
      · exact ⟨_, ProjFieldHead.def_nodef hh hv h0 (fun cv a b h => hf ⟨cv, a, b, h⟩)⟩
  · exact ⟨_, ProjFieldHead.def_other hh hv h4⟩

/-- No definition at the head: no field. -/
theorem of_undef {v : NodeE} (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some v) (hd : projFieldDefH fe f σ = .ok (false, σ')) :
    projFieldOfHF2 k fe d f sn i σ = .ok (none, σ) := by
  by_cases h4 : tagOf (.e v) = 4
  · obtain ⟨c, us, rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_const_tag h4
    by_cases h0 : σ.store.declOf c = 0
    · exact ProjFieldOf.of_w0 hh hv h0
    · by_cases hf : ∃ cv a b, fe.findV σ.store c = some (.defnInfo cv a b)
      · obtain ⟨cv, a, b, hf⟩ := hf
        rw [ProjFieldHead.def_yes hh hv h0 hf] at hd; cases hd
      · exact ProjFieldOf.of_nodef hh hv h0 (fun cv a b h => hf ⟨cv, a, b, h⟩)
  · exact ProjFieldOf.of_other hh hv h4

/-- A definition at the head: the projection's node is made and reduced. -/
theorem of_def {v : NodeE} {p w : Handle} (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some v) (hd : projFieldDefH fe f σ = .ok (true, σ'))
    (hm : mkProjHF2 sn i f σ = .ok (p, σ1)) (hw : k.whnfCore false d p σ1 = .ok (w, σ2)) :
    projFieldOfHF2 k fe d f sn i σ = .ok (some (if w = p then none else some w), σ2) := by
  by_cases h4 : tagOf (.e v) = 4
  · obtain ⟨c, us, rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_const_tag h4
    by_cases h0 : σ.store.declOf c = 0
    · rw [ProjFieldHead.def_w0 hh hv h0] at hd; cases hd
    · by_cases hf : ∃ cv a b, fe.findV σ.store c = some (.defnInfo cv a b)
      · obtain ⟨cv, a, b, hf⟩ := hf
        exact ProjFieldOf.of_field hh hv h0 hf hm hw
      · rw [ProjFieldHead.def_nodef hh hv h0 (fun cv a b h => hf ⟨cv, a, b, h⟩)] at hd; cases hd
  · rw [ProjFieldHead.def_other hh hv h4] at hd; cases hd

/-- The two heads may be asked in either order: no definition at the first one is no answer. -/
theorem headed_undef {v w : NodeE} {hg : Nat} (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some v) (hh' : Red.appFnS σ.store g = some hg)
    (hv' : σ.store.viewE? hg = some w) (hd : projFieldDefH fe f σ = .ok (false, σ')) : headed k fe d e f g sn i xs ys σ = .ok (none, σ) := by
  obtain ⟨r, hr⟩ := def_total (fe := fe) hh' hv'
  cases r with
  | false => exact headed_no hr
  | true => rw [headed_yes hr]; exact tail_none (of_undef hh hv hd)

/-- What the second field decides. -/
def AfterG (k : KnotH) (fe : EnvV) (d : Nat) (e : Bool) (g sn i w : Nat) (xs ys : List Handle) (M : Except Stop (Option Bool × RState)) (σ : RState) : Prop :=
  ∀ r σ2, projFieldOfHF2 k fe d g sn i σ = .ok (r, σ2) → M = match r with
    | some (some w') => if w = w' ∧ xs ≠ ys then maskM k fe d e w (xs.zip ys) σ2 else twoM k d w w' (xs.zip ys) σ2
    | _ => .ok (none, σ2)

/-- Behind the first field, one of two different structures, the second field decides. -/
theorem tail_after {w : Handle} (h : projFieldOfHF2 k fe d f sn i σ = .ok (some (some w), σ1)) (hne : f ≠ g) :
    AfterG k fe d e g sn i w xs ys (tail k fe d e f g sn i xs ys σ) σ1 := by
  intro r σ2 h2
  rcases r with _ | _ | w'
  · exact tail_diff_old h hne h2 (fun w' h => by cases h)
  · exact tail_diff_old h hne h2 (fun w' h => by cases h)
  · by_cases hw : w = w' ∧ xs ≠ ys
    · obtain ⟨rfl, hxy⟩ := hw
      show _ = if w = w ∧ xs ≠ ys then _ else _
      rw [ite_eq_left ⟨rfl, hxy⟩]; exact tail_diff_mask h hne h2 hxy
    · show _ = if w = w' ∧ xs ≠ ys then _ else _
      rw [ite_eq_right hw]; exact tail_diff_two h hne h2 hw

end Model

/-- Two numbers of 32 bits in one register. -/
theorem or_pack {r r' : BitVec 64} {a b : Nat} (h : r.toNat = a) (ha : a < 2 ^ 32) (h' : r'.toNat = b) (hb : b < 2 ^ 32) :
    (r ||| r' <<< 32).toNat = a + 2 ^ 32 * b := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, h, h', Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.or_comm, Nat.mul_comm b,
    ← Nat.two_pow_add_eq_or_of_lt ha, Nat.add_comm]

/-- The question for the head has one answer at every state that stands for the environment. -/
def DefStable (V : KView) : Prop :=
  ∀ {fe : EnvV} {xi xi' : KImg V} {σ σ' : RState} {f h : Handle} {v : NodeE}, KRep V fe xi σ → KRep V fe xi' σ' → σ.store.Ext σ'.store → Red.appFnS σ.store f = some h →
    σ.store.viewE? h = some v → projFieldDefH fe f σ = .ok (true, σ) → Red.appFnS σ'.store f = some h ∧ projFieldDefH fe f σ' = .ok (true, σ')

/-! ## The straight line -/

section Line

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)
variable {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V PA) (ha hb : Nat) (as bs : List Handle) (R : SepProp) (ra : Int64) (t : MachineData)

/-- The exits of the block. -/
abbrev Out (N : Nat) : Int64 → MachineData → Prop :=
  fun a s' => Runs a s' ((cutsF V K n x ha hb as bs R ra t).Tgt ((fieldC V K n).Outcome 0 x R ra t) N)

include hk

set_option maxHeartbeats 8000000 in
/-- The second field is made and reduced, and the two are compared. -/
theorem field_g {nm N : Nat} (hnm : nm + 48 ≤ cStackSlack) (hN : 2 ^ 19 < N) (hmp : (mkProjK V nm).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hwc : (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core")) (q : Pf) (g : Sf V) (f0 w : Nat) (hd0 : Nat) (v0 : NodeE) {Q : MachineData → Prop} {s : MachineData}
    (hA : PreA V n x t ha hb as bs q g s) (hbp : s.regs.rbp.toBitVec.toNat = w) (hlw : LiveE g.σ.store w) (hdx : s.regs.rdx.toBitVec.toNat = f0) (hlf : LiveE g.σ.store f0)
    (h13 : s.regs.r13.toBitVec.toNat = q.vp) (hfnd : Found V x q) (hh : Red.appFnS g.σ.store f0 = some hd0) (hv : g.σ.store.viewE? hd0 = some v0) (hd : projFieldDefH x.fe f0 g.σ = .ok (true, g.σ))
    (hM : AfterG (K x.fe n x.e) x.fe x.a.d x.e f0 q.sn q.i w (as.drop q.m) (bs.drop q.m) (Mdl V K n x x.σ) g.σ) :
    wpS (⸨prog|
      movl 8(%r15,%r13,4), %edi
      movq 24(%r15,%r13,4), %rsi
      callq st_mk_proj
      movl %eax, %r13d
      movl %eax, %edi
      xorl %esi, %esi
      movq %r12, %rdx
      callq whnf_core
      cmpl %eax, %r13d
      je proj_field__old
      movl %eax, %r13d
      cmpl %eax, %ebp
      jne proj_field__two
      cmpl $0, 4(%rsp)
      je proj_field__two
      jmp proj_field__mask⸩) Q (Out V K n x ha hb as bs R ra t N) s (Satisfies (MemS V x R ra t g s.regs.rsp.toBitVec)) := by
  unfold Out
  obtain ⟨hP, hc, hfw, hbx⟩ := hA
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have hok := hrep.1
  have hsl : cStackSlack = 331776 := rfl
  obtain ⟨ve, hve⟩ := hfnd.2.2
  have hvp := hX.viewE? hve
  obtain ⟨hp2, -, hp6, hp8⟩ := ProjPair.Pair.proj_units hok hvp
  obtain ⟨hsn, -, -, hi64, -, hdn⟩ := ProjPair.proj_facts hok hvp
  obtain ⟨-, -, -, -, hvp32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvp
  have hB : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [h15]; exact hP.kacc.1.2.1
  have hv2 : s.regs.r13.toBitVec.toNat + 2 < g.xi.img.us.length := by omega
  have hv6 : s.regs.r13.toBitVec.toNat + 6 < g.xi.img.us.length := by omega
  have hv7 : s.regs.r13.toBitVec.toNat + 7 < g.xi.img.us.length := by omega
  have hrsn : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32)).toNat = q.sn := by
    rw [h13, hp2]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
  have hri : (u64At g.xi.img.us (s.regs.r13.toBitVec.toNat + 6)).toNat = q.i := by
    rw [h13, hp6, BitVec.toNat_ofNat]; omega
  simp only [MemS]
  rw [kc_split, ← h15]
  xrun hk
  xcallK hmp with (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨q.sn, q.i, f0⟩ : HNH)) (frame := F1)
  case hmem =>
    simp only [KAt]
    rw [kc_split, ← h15]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hrsn, hri, hdx, hdn, hlf⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlo
  case hneed => show x.lo.toNat + nm + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s1 p σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
  obtain ⟨hr1, hl1⟩ := hres1
  have hr1' : s1.regs.rax.toBitVec.toNat = p := hr1
  have hP1 := hP.step hrep1 hgeo1 hext1 hφ1 hpk1 (s' := s) (hdf := hdf) (hk := hkept)
  have h132 := hl1.lt32 hrep1.1.wf
  simp only [Handle] at h132
  simp only [KAt]
  xrun hk
  xcallK hwc with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨p, false, x.a.d⟩ : HFD)) (frame := F2)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx hr1' h132, rfl, h12, hl1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hφ1 hφn
  case htop => exact Nat.le_trans hφ1 hφt
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP1.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s2 w' σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2
  obtain ⟨hr2, hl2⟩ := hres2
  have hr2' : s2.regs.rax.toBitVec.toNat = w' := hr2
  have hP2 := hP1.step hrep2 hgeo2 hext2 hφ2 hpk2 (s' := s) (hdf := hdf) (hk := hkept)
  have h232 := hl2.lt32 hrep2.1.wf
  simp only [Handle] at h232
  have hof := hM _ _ (of_def hh hv hd hm1 hm2)
  have hlw2 := (hlw.ext hext1).ext hext2
  have hw32 := hlw2.lt32 hrep2.1.wf
  simp only [Handle] at hw32
  have hz1 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = p := by rw [BitVec.toNat_setWidth, hr1']; omega
  have hz2 : (BitVec.setWidth 32 s2.regs.rax.toBitVec).toNat = w' := by rw [BitVec.toNat_setWidth, hr2']; omega
  have hzw : (BitVec.setWidth 32 s.regs.rbp.toBitVec).toNat = w := by rw [BitVec.toNat_setWidth, hbp]; omega
  have hzi : ∀ {r r' : BitVec 32} {v v' : Nat}, r.toNat = v → r'.toNat = v' → v = v' → r = r' :=
    fun h h' e => BitVec.eq_of_toNat_eq (h.trans (e.trans h'.symm))
  simp only [KAt, Fr]
  xrun hk stops (cutsF V K n x ha hb as bs R ra t)
  ·
    rename_i he
    have e : w' = p := by rw [← hz1, ← hz2, he]
    subst e
    rw [ite_eq_left rfl] at hof
    xcut (.old q { g with σ := σ2, xi := x2, φ := φ2 })
    · exact ⟨hP2.same, hof⟩
    · simp only [MemS, Fr]; xsep hm
    · exact Nat.lt_trans (by decide : 3 < 2 ^ 19) hN
  all_goals
    have hne : w' ≠ p := by
      intro e
      have hb := ‹(BitVec.setWidth 32 s1.regs.rax.toBitVec == BitVec.setWidth 32 s2.regs.rax.toBitVec) = false›
      rw [hzi hz1 hz2 e.symm, beq_self_eq_true] at hb
      cases hb
    rw [ite_eq_right hne] at hof
  ·
    rename_i he
    have e : w ≠ w' := by
      intro e
      rw [hzi hzw hz2 e, beq_self_eq_true] at he
      cases he
    simp only [ite_eq_right (fun h : w = w' ∧ as.drop q.m ≠ bs.drop q.m => e h.1)] at hof
    xcut (.two q { g with σ := σ2, xi := x2, φ := φ2 } w w')
    · exact ⟨⟨hP2.same, hc, hfw, hbx⟩, hbp, zx hr2' h232, hlw2, hl2, hof⟩
    · simp only [MemS, Fr]; xsep hm
    · exact Nat.lt_trans (by decide : 2 ^ 17 < 2 ^ 19) hN
  ·
    rename_i h0
    have e := hfw.2.mp h0
    simp only [ite_eq_right (fun h : w = w' ∧ as.drop q.m ≠ bs.drop q.m => h.2 e)] at hof
    xcut (.two q { g with σ := σ2, xi := x2, φ := φ2 } w w')
    · exact ⟨⟨hP2.same, hc, hfw, hbx⟩, hbp, zx hr2' h232, hlw2, hl2, hof⟩
    · simp only [MemS, Fr]; xsep hm
    · exact Nat.lt_trans (by decide : 2 ^ 17 < 2 ^ 19) hN
  ·
    rename_i he h0
    have e : w = w' := by rw [← hzw, ← hz2, he]
    subst e
    have h1 : as.drop q.m ≠ bs.drop q.m := by
      intro e
      rw [hfw.2.mpr e, beq_self_eq_true] at h0
      cases h0
    dsimp only at hof
    rw [ite_eq_left ⟨rfl, h1⟩] at hof
    xcut (.mask q { g with σ := σ2, xi := x2, φ := φ2 } w)
    · exact ⟨⟨hP2.same, hc, hfw, hbx⟩, zx hr2' h232, hbp, hlw2, hof⟩
    · simp only [MemS, Fr]; xsep hm
    · exact hN

set_option maxHeartbeats 8000000 in
/-- The first field is made and reduced. -/
theorem field_f {nm N : Nat} (hds : DefStable V) (hnm : nm + 48 ≤ cStackSlack) (hN : 2 ^ 19 < N) (hmp : (mkProjK V nm).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hwc : (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core")) (q : Pf) (g : Sf V) (f0 g0 : Nat) (hd0 hd1 : Nat) (v0 v1 : NodeE) {Q : MachineData → Prop} {s : MachineData}
    (hA : PreA V n x t ha hb as bs q g s) (hbp : s.regs.rbp.toBitVec.toNat = g0) (hlg : LiveE g.σ.store g0) (hdx : s.regs.rdx.toBitVec.toNat = f0) (hlf : LiveE g.σ.store f0)
    (h13 : s.regs.r13.toBitVec.toNat = q.vp) (hfnd : Found V x q) (hh : Red.appFnS g.σ.store f0 = some hd0) (hv : g.σ.store.viewE? hd0 = some v0) (hd : projFieldDefH x.fe f0 g.σ = .ok (true, g.σ))
    (hh' : Red.appFnS g.σ.store g0 = some hd1) (hv' : g.σ.store.viewE? hd1 = some v1) (hd' : projFieldDefH x.fe g0 g.σ = .ok (true, g.σ)) (hne : f0 ≠ g0)
    (hM : Mdl V K n x x.σ = tail (K x.fe n x.e) x.fe x.a.d x.e f0 g0 q.sn q.i (as.drop q.m) (bs.drop q.m) g.σ) :
    wpS (⸨prog|
      movl 8(%r15,%r13,4), %edi
      movq 24(%r15,%r13,4), %rsi
      callq st_mk_proj
      movl %eax, %edi
      shlq $32, %rax
      orq %rax, %rbp
      xorl %esi, %esi
      movq %r12, %rdx
      callq whnf_core
      movl %ebp, %edx
      shrq $32, %rbp
      cmpl %eax, %ebp
      je proj_field__old
      movl %eax, %ebp
      movl 8(%r15,%r13,4), %edi
      movq 24(%r15,%r13,4), %rsi
      callq st_mk_proj
      movl %eax, %r13d
      movl %eax, %edi
      xorl %esi, %esi
      movq %r12, %rdx
      callq whnf_core
      cmpl %eax, %r13d
      je proj_field__old
      movl %eax, %r13d
      cmpl %eax, %ebp
      jne proj_field__two
      cmpl $0, 4(%rsp)
      je proj_field__two
      jmp proj_field__mask⸩) Q (Out V K n x ha hb as bs R ra t N) s (Satisfies (MemS V x R ra t g s.regs.rsp.toBitVec)) := by
  unfold Out
  obtain ⟨hP, hc, hfw, hbx⟩ := hA
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have hok := hrep.1
  have hsl : cStackSlack = 331776 := rfl
  have hg32 := hlg.lt32 hok.wf
  simp only [Handle] at hg32
  obtain ⟨ve, hve⟩ := hfnd.2.2
  have hvp := hX.viewE? hve
  obtain ⟨hp2, -, hp6, hp8⟩ := ProjPair.Pair.proj_units hok hvp
  obtain ⟨hsn, -, -, hi64, -, hdn⟩ := ProjPair.proj_facts hok hvp
  obtain ⟨-, -, -, -, hvp32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvp
  have hB : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [h15]; exact hP.kacc.1.2.1
  have hv2 : s.regs.r13.toBitVec.toNat + 2 < g.xi.img.us.length := by omega
  have hv6 : s.regs.r13.toBitVec.toNat + 6 < g.xi.img.us.length := by omega
  have hv7 : s.regs.r13.toBitVec.toNat + 7 < g.xi.img.us.length := by omega
  have hrsn : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32)).toNat = q.sn := by
    rw [h13, hp2]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
  have hri : (u64At g.xi.img.us (s.regs.r13.toBitVec.toNat + 6)).toNat = q.i := by
    rw [h13, hp6, BitVec.toNat_ofNat]; omega
  simp only [MemS]
  rw [kc_split, ← h15]
  xrun hk
  xcallK hmp with (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨q.sn, q.i, f0⟩ : HNH)) (frame := F1)
  case hmem =>
    simp only [KAt]
    rw [kc_split, ← h15]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hrsn, hri, hdx, hdn, hlf⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlo
  case hneed => show x.lo.toNat + nm + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s1 p σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
  obtain ⟨hr1, hl1⟩ := hres1
  have hr1' : s1.regs.rax.toBitVec.toNat = p := hr1
  have hP1 := hP.step hrep1 hgeo1 hext1 hφ1 hpk1 (s' := s) (hdf := hdf) (hk := hkept)
  have h132 := hl1.lt32 hrep1.1.wf
  simp only [Handle] at h132
  simp only [KAt]
  xrun hk
  have hpkd := or_pack hbp hg32 hr1' h132
  generalize s.regs.rbp.toBitVec ||| s1.regs.rax.toBitVec <<< 32 = pk at hpkd ⊢
  generalize s1.regs.rax.toBitVec <<< 32 = rx
  xcallK hwc with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨p, false, x.a.d⟩ : HFD)) (frame := F2)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx hr1' h132, rfl, h12, hl1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hφ1 hφn
  case htop => exact Nat.le_trans hφ1 hφt
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP1.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s2 w σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2
  obtain ⟨hr2, hl2⟩ := hres2
  have hr2' : s2.regs.rax.toBitVec.toNat = w := hr2
  have hP2 := hP1.step hrep2 hgeo2 hext2 hφ2 hpk2 (s' := s) (hdf := hdf) (hk := hkept)
  have h232 := hl2.lt32 hrep2.1.wf
  simp only [Handle] at h232
  have hof := of_def (k := K x.fe n x.e) (d := x.a.d) hh hv hd hm1 hm2
  have hlo32 := tops_lo hpkd hg32
  have hhi32 := tops_hi hpkd hg32
  have hz1 : (BitVec.setWidth 32 (pk >>> 32)).toNat = p := by rw [BitVec.toNat_setWidth, hhi32]; omega
  have hz2 : (BitVec.setWidth 32 s2.regs.rax.toBitVec).toNat = w := by rw [BitVec.toNat_setWidth, hr2']; omega
  simp only [KAt]
  xstep 4
  ·
    rename_i he
    have e : w = p := by rw [← hz1, ← hz2, he]
    subst e
    rw [ite_eq_left rfl] at hof
    xcut (.old q { g with σ := σ2, xi := x2, φ := φ2 })
    · exact ⟨hP2.same, hM.trans (tail_diff_none hof hne)⟩
    · simp only [MemS]; xsep hm
    · exact Nat.lt_trans (by decide : 3 < 2 ^ 19) hN
  rename_i he
  have hwp : w ≠ p := by
    intro e
    rw [BitVec.eq_of_toNat_eq (hz1.trans (e.symm.trans hz2.symm)), beq_self_eq_true] at he
    cases he
  rw [ite_eq_right hwp] at hof
  have hX2 := hext1.trans hext2
  obtain ⟨hh2, hd2⟩ := hds hrep hrep2 hX2 hh' hv' hd'
  xstep 1
  refine wk_mem (P' := MemS V x R ra t { g with σ := σ2, xi := x2, φ := φ2 } s.regs.rsp.toBitVec) ?_ (field_g V K hk n x ha hb as bs R ra t hnm hN hmp hwc q { g with σ := σ2, xi := x2, φ := φ2 } g0 w hd1 v1
    ⟨hP2.same, hc, hfw, hbx⟩ (zx hr2' h232) hl2 ((ProjField.zx32 _).trans hlo32) (hlg.ext hX2) h13 hfnd hh2 (hX2.viewE? hv') hd2 (by rw [hM]; exact tail_after hof hne))
  simp only [MemS]; xent

end Line

end ConLecheX86.F2.Prove.F7.ProjField16
